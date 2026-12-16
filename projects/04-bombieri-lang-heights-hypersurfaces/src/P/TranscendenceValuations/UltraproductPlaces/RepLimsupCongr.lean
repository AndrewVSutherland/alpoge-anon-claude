import P.TranscendenceValuations.MordellLangCurves.EventuallyCofiniteDom
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit
open MvPolynomial IntermediateField Filter FunctionFieldHeights ENNReal
noncomputable section

structure UltrafilterTendstoAtTopRepData : Type 1 where
  I : Type
  U : Ultrafilter I
  J : I → ℝ
  tendstoGtHyperfilter : Tendsto J U atTop

namespace UltrafilterTendstoAtTopRepData
variable (σ : UltrafilterTendstoAtTopRepData) {ι : Type} [Fintype ι]
abbrev Q : Type := Germ (σ.U : Filter σ.I) AlgebraicClosureCarrier
instance : Algebra AlgebraicClosureCarrier σ.Q := ((Germ.coeRingHom (σ.U : Filter σ.I)).comp (Pi.constRingHom σ.I AlgebraicClosureCarrier)).toAlgebra
instance : CharZero σ.Q := charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier σ.Q).injective
instance : IsAlgClosed σ.Q := .of_exists_root _ fun p hm hi => by
  obtain ⟨P, rfl, h1, h2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective (f := Germ.coeRingHom (σ.U : Filter σ.I)) Quot.mk_surjective p) hm
  choose x hx using fun i => IsAlgClosed.exists_root (P.map (Pi.evalRingHom (fun _ => AlgebraicClosureCarrier) i))
    (Polynomial.natDegree_pos_iff_degree_pos.1 (by rw [h2.natDegree_map, h1]; exact hi.natDegree_pos)).ne'
  refine ⟨Germ.coeRingHom _ x, ?_⟩
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, show P.eval x = 0 from funext fun i =>
    (Polynomial.eval₂_at_apply (Pi.evalRingHom (fun _ => AlgebraicClosureCarrier) i) x).symm.trans ((Polynomial.eval_map _ _).symm.trans (hx i)),
    map_zero]
def rep (a : σ.Q) : σ.I → AlgebraicClosureCarrier := Quotient.out a
def mvPolynomialIffHyperfilter (f : σ.I → ℝ) : ℝ≥0∞ := limsup (fun i => ENNReal.ofReal (f i / σ.J i)) σ.U
def gam (a : ι → σ.Q) : ℝ≥0∞ := σ.mvPolynomialIffHyperfilter fun i => affineHeightImpl fun j => σ.rep (a j) i
def hasDerivAtEqEta (a : σ.Q) : ℝ≥0∞ := σ.mvPolynomialIffHyperfilter fun i => subfieldToReal (σ.rep a i)
def IntermediateFieldFiniteDimensional (a : σ.Q) (D : ℕ) : Prop := ∀ᶠ i in σ.U, (minpoly ℚ (σ.rep a i)).natDegree ≤ D
def MatrixDerivationCondition (a : σ.Q) : Prop := (∃ D, σ.IntermediateFieldFiniteDimensional a D) ∧ σ.hasDerivAtEqEta a = 0 ∧ σ.gam ![1, a] ≠ ⊤

structure Pt (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] where
  O : ValuationSubring Ω
  φ : O →+* σ.Q
  elimBound_3 : Over AlgebraicClosureCarrier O
  const : ∀ c, φ ⟨_, elimBound_3 c⟩ = algebraMap _ _ c
  ker : ∀ a : O, φ a = 0 ↔ O.valuation a < 1
open Classical in
def Pt.val {σ : UltrafilterTendstoAtTopRepData} {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (e : σ.Pt Ω) (a : Ω) : σ.Q :=
  if h : a ∈ e.O then e.φ ⟨a, h⟩ else 0

theorem aIdentity_12 (a : σ.Q) : ((σ.rep a : σ.I → AlgebraicClosureCarrier) : σ.Q) = a := Quotient.out_eq' a
theorem repIdentity_4 (f : σ.I → AlgebraicClosureCarrier) : ∀ᶠ i in σ.U, σ.rep (f : σ.Q) i = f i := Germ.coe_eq.1 (σ.aIdentity_12 _)
theorem repIff_2 {a b : σ.Q} : a = b ↔ ∀ᶠ i in σ.U, σ.rep a i = σ.rep b i := ⟨fun h => h ▸ .of_forall fun _ => rfl, fun h =>
  (σ.aIdentity_12 a).symm.trans ((Germ.coe_eq.2 h).trans (σ.aIdentity_12 b))⟩
theorem repIdentity_5 {a : σ.Q} {f : σ.I → AlgebraicClosureCarrier} (h : a = f) : ∀ᶠ i in σ.U, σ.rep a i = f i := h ▸ σ.repIdentity_4 f
theorem repEqOne : ∀ᶠ i in σ.U, σ.rep 1 i = 1 := σ.repIdentity_4 fun _ => 1
theorem repEqZero_2 : ∀ᶠ i in σ.U, σ.rep 0 i = 0 := σ.repIdentity_4 fun _ => 0
theorem repEqC (c : AlgebraicClosureCarrier) : ∀ᶠ i in σ.U, σ.rep (algebraMap AlgebraicClosureCarrier σ.Q c) i = c := σ.repIdentity_4 fun _ => c
theorem repIdentity_2 (a b : σ.Q) : ∀ᶠ i in σ.U, σ.rep (a + b) i = σ.rep a i + σ.rep b i :=
  σ.repIdentity_5 (f := σ.rep a + σ.rep b) (by rw [Germ.coe_add, aIdentity_12, aIdentity_12])
theorem repIdentity (a b : σ.Q) : ∀ᶠ i in σ.U, σ.rep (a * b) i = σ.rep a i * σ.rep b i :=
  σ.repIdentity_5 (f := σ.rep a * σ.rep b) (by rw [Germ.coe_mul, aIdentity_12, aIdentity_12])
theorem repIdentity_6 (a : σ.Q) : ∀ᶠ i in σ.U, σ.rep a⁻¹ i = (σ.rep a i)⁻¹ :=
  σ.repIdentity_5 (f := (σ.rep a)⁻¹) (by rw [Germ.coe_inv, aIdentity_12])
theorem repIdentity_10 (a : σ.Q) (n : ℕ) : ∀ᶠ i in σ.U, σ.rep (a ^ n) i = σ.rep a i ^ n :=
  σ.repIdentity_5 (f := σ.rep a ^ n) (by rw [Germ.coe_pow, aIdentity_12])
theorem repIff (a : σ.Q) : ∀ᶠ i in σ.U, σ.rep a i = 0 ↔ a = 0 := by
  rcases eq_or_ne a 0 with rfl | h
  · exact σ.repEqZero_2.mono fun i h => by simp [h]
  · exact (Ultrafilter.eventually_not.2 fun e => h ((σ.aIdentity_12 a).symm.trans (Germ.coe_eq.2 e))).mono fun i e =>
      iff_of_false e h
theorem algebraMapNeZero_4 {a : ι → σ.Q} (h : a ≠ 0) : ∀ᶠ i in σ.U, (fun j => σ.rep (a j) i) ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  exact (σ.repIff (a j)).mono fun i h e => hj (h.1 (congrFun e j))
theorem repEqAeval {τ : Type} (y : τ → σ.Q)
    (P : MvPolynomial τ AlgebraicClosureCarrier) : ∀ᶠ i in σ.U, σ.rep (aeval y P) i = aeval (fun j => σ.rep (y j) i) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [aeval_C]; exact σ.repEqC c
  | add p q hp hq => filter_upwards [hp, hq, σ.repIdentity_2 (aeval y p) (aeval y q)] with i a b c; rw [map_add, map_add, c, a, b]
  | mul_X p j hp => filter_upwards [hp, σ.repIdentity (aeval y p) (y j)] with i a c; rw [map_mul, map_mul, aeval_X, aeval_X, c, a]
theorem repIdentity_9 (a b : σ.Q) (c : AlgebraicClosureCarrier) (n : ℕ) : ∀ᶠ i in σ.U, σ.rep (a + b) i = σ.rep a i + σ.rep b i ∧
    σ.rep (a * b) i = σ.rep a i * σ.rep b i ∧ σ.rep a⁻¹ i = (σ.rep a i)⁻¹ ∧ σ.rep (a ^ n) i = σ.rep a i ^ n ∧
    σ.rep (algebraMap AlgebraicClosureCarrier σ.Q c) i = c ∧ (σ.rep a i = 0 ↔ a = 0) := (σ.repIdentity_2 a b).and ((σ.repIdentity a b).and ((σ.repIdentity_6 a).and
    ((σ.repIdentity_10 a n).and ((σ.repEqC c).and (σ.repIff a)))))
theorem polynomialEqEval_10 (χ : Polynomial σ.Q) : ∃ p : σ.I → Polynomial AlgebraicClosureCarrier, (∀ᶠ i in σ.U, (p i).natDegree = χ.natDegree ∧
    ∀ n, (p i).coeff n = 0 ∧ χ.coeff n = 0 ∨ n ∈ χ.support ∧ (p i).coeff n = σ.rep (χ.coeff n) i) ∧
    ∀ a, ∀ᶠ i in σ.U, σ.rep (χ.eval a) i = (p i).eval (σ.rep a i) ∧
      σ.rep (χ.derivative.eval a) i = (p i).derivative.eval (σ.rep a i) := by
  obtain ⟨P, hP⟩ : ∃ P : Polynomial (σ.I → AlgebraicClosureCarrier), ∀ n, P.coeff n = if n ∈ χ.support then σ.rep (χ.coeff n) else 0 :=
    ⟨∑ n ∈ χ.support, Polynomial.monomial n (σ.rep (χ.coeff n)), fun n => by
      simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']⟩
  have e : P.map (Germ.coeRingHom (σ.U : Filter σ.I)) = χ := Polynomial.ext fun n => by
    rw [Polynomial.coeff_map, hP]
    split_ifs with h
    exacts [σ.aIdentity_12 _, (map_zero _).trans (Polynomial.notMem_support_iff.1 h).symm]
  have ev : ∀ (P : Polynomial (σ.I → AlgebraicClosureCarrier)) (a : σ.Q), ∀ᶠ i in σ.U, σ.rep ((P.map (Germ.coeRingHom (σ.U : Filter σ.I))).eval a) i =
      (P.map (Pi.evalRingHom (fun _ => AlgebraicClosureCarrier) i)).eval (σ.rep a i) := fun P a =>
    (σ.repIdentity_5 (f := P.eval (σ.rep a)) (by
      rw [Polynomial.eval_map]
      exact (congrArg (P.eval₂ _) (σ.aIdentity_12 a).symm).trans (Polynomial.eval₂_at_apply _ (σ.rep a)))).mono fun i h =>
      h.trans ((Polynomial.eval₂_at_apply (Pi.evalRingHom (fun _ => AlgebraicClosureCarrier) i) _).symm.trans (Polynomial.eval_map _ _).symm)
  refine ⟨fun i => P.map (Pi.evalRingHom (fun _ => AlgebraicClosureCarrier) i), ?_, fun a => ?_⟩
  · filter_upwards [(eventually_all_finset χ.support).2 fun n _ => σ.repIff (χ.coeff n)] with i h
    have c : ∀ n, (P.map (Pi.evalRingHom (fun _ => AlgebraicClosureCarrier) i)).coeff n = 0 ∧ χ.coeff n = 0 ∨
        n ∈ χ.support ∧ (P.map (Pi.evalRingHom (fun _ => AlgebraicClosureCarrier) i)).coeff n = σ.rep (χ.coeff n) i := fun n => by
      rw [Polynomial.coeff_map, hP]
      split_ifs with h
      exacts [.inr ⟨h, rfl⟩, .inl ⟨rfl, Polynomial.notMem_support_iff.1 h⟩]
    refine ⟨Polynomial.natDegree_eq_of_degree_eq (congrArg Finset.max (Finset.ext fun n => ?_)), c⟩
    rw [Polynomial.mem_support_iff, Polynomial.mem_support_iff]
    rcases c n with q | q
    exacts [by simp only [q.1, q.2, ne_eq, not_true], by rw [q.2, Ne, h n q.1]]
  · simpa only [← Polynomial.derivative_map, e] using (ev P a).and (ev P.derivative a)
theorem wittVector_3 {X : Type} (Φ : ℕ → σ.I → X → Prop) (hm : ∀ n n' i x, n ≤ n' → Φ n' i x → Φ n i x)
    (h : ∀ n, ∀ᶠ i in σ.U, ∃ x, Φ n i x) : ∃ x : σ.I → X, ∀ n, ∀ᶠ i in σ.U, Φ n i (x i) := by
  classical
  obtain ⟨x, hx⟩ := ((h 0).mono fun i h =>
    Nat.findGreatest_spec (P := fun n => ∃ x, Φ n i x) (Nat.zero_le ⌊σ.J i⌋₊) h).choice
  refine ⟨x, fun n => ?_⟩
  filter_upwards [hx, h n, σ.tendstoGtHyperfilter.eventually_ge_atTop n] with i a b c
  exact hm _ _ _ _ (Nat.le_findGreatest (Nat.le_floor c) b) a

def limsupENNReal (f : σ.I → ℝ≥0∞) : ℝ≥0∞ := limsup (fun i => f i / ENNReal.ofReal (σ.J i)) σ.U
theorem tendstoGtENNReal (f : σ.I → ℝ≥0∞) : Tendsto (fun i => f i / ENNReal.ofReal (σ.J i)) σ.U (nhds (σ.limsupENNReal f)) := by
  have h : Tendsto (fun i => f i / ENNReal.ofReal (σ.J i)) σ.U (nhds _) :=
    (σ.U.map fun i => f i / ENNReal.ofReal (σ.J i)).le_nhds_lim
  rwa [limsupENNReal, h.limsup_eq]
theorem limsupENNRealIdentity (f : σ.I → ℝ) : σ.mvPolynomialIffHyperfilter f = σ.limsupENNReal fun i => ENNReal.ofReal (f i) := limsup_congr ((σ.tendstoGtHyperfilter.eventually_gt_atTop 0).mono fun _ h => ofReal_div_of_pos h)
theorem limsupENNRealBound {f g : σ.I → ℝ≥0∞} (h : ∀ᶠ i in σ.U, f i ≤ g i) : σ.limsupENNReal f ≤ σ.limsupENNReal g := le_of_tendsto_of_tendsto (σ.tendstoGtENNReal f) (σ.tendstoGtENNReal g)
  (h.mono fun _ h => ENNReal.div_le_div_right h _)
theorem limsupENNRealIdentity_3 (f g : σ.I → ℝ≥0∞) : σ.limsupENNReal (fun i => f i + g i) = σ.limsupENNReal f + σ.limsupENNReal g := tendsto_nhds_unique (σ.tendstoGtENNReal _)
  (by simpa only [ENNReal.add_div] using (σ.tendstoGtENNReal f).add (σ.tendstoGtENNReal g))
theorem limsupENNRealIdentity_2 {c : ℝ≥0∞} (hc : c ≠ ⊤) (f : σ.I → ℝ≥0∞) : σ.limsupENNReal (fun i => c * f i) = c * σ.limsupENNReal f := tendsto_nhds_unique (σ.tendstoGtENNReal _)
  (by simpa only [mul_div_assoc] using ENNReal.Tendsto.const_mul (σ.tendstoGtENNReal f) (.inr hc))
theorem limsupENNRealEqZero {c : ℝ≥0∞} (hc : c ≠ ⊤) : σ.limsupENNReal (fun _ => c) = 0 := tendsto_nhds_unique (σ.tendstoGtENNReal _)
  (ENNReal.div_top (a := c) ▸ ENNReal.Tendsto.const_div (tendsto_ofReal_atTop.comp σ.tendstoGtHyperfilter) (.inr hc))
theorem eNNRealBound_3 {f g : σ.I → ℝ} {p q C : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : ∀ᶠ i in σ.U, p * f i ≤ q * g i + C) :
    ENNReal.ofReal p * σ.mvPolynomialIffHyperfilter f ≤ ENNReal.ofReal q * σ.mvPolynomialIffHyperfilter g := by
  rw [limsupENNRealIdentity, limsupENNRealIdentity, ← σ.limsupENNRealIdentity_2 ofReal_ne_top, ← σ.limsupENNRealIdentity_2 ofReal_ne_top, ← add_zero (σ.limsupENNReal fun i => .ofReal q * _),
    ← σ.limsupENNRealEqZero (c := .ofReal C) ofReal_ne_top, ← limsupENNRealIdentity_3]
  refine σ.limsupENNRealBound (h.mono fun i h => ?_)
  rw [← ofReal_mul hp, ← ofReal_mul hq]
  exact (ofReal_le_ofReal h).trans ofReal_add_le
theorem addBound_164 (f g : σ.I → ℝ) : σ.mvPolynomialIffHyperfilter (fun i => f i + g i) ≤ σ.mvPolynomialIffHyperfilter f + σ.mvPolynomialIffHyperfilter g := by
  rw [limsupENNRealIdentity, limsupENNRealIdentity, limsupENNRealIdentity, ← limsupENNRealIdentity_3]
  exact σ.limsupENNRealBound (.of_forall fun i => ofReal_add_le)
theorem oneIdentity_32 : σ.mvPolynomialIffHyperfilter σ.J = 1 := (limsup_congr ((σ.tendstoGtHyperfilter.eventually_gt_atTop 0).mono fun _ h => by
  rw [div_self h.ne', ofReal_one])).trans (limsup_const 1)
theorem mulBoundInProof_111 {f : σ.I → ℝ} {c : ℝ} (h : σ.mvPolynomialIffHyperfilter f < ENNReal.ofReal c) : ∀ᶠ i in σ.U, f i ≤ c * σ.J i := ((eventually_lt_of_limsup_lt h).and (σ.tendstoGtHyperfilter.eventually_gt_atTop 0)).mono
  fun _ h => (div_le_iff₀ h.2).1 (ofReal_lt_ofReal_iff'.1 h.1).1.le
theorem limsupCongrMonoEq {f g : σ.I → ℝ} (h : ∀ᶠ i in σ.U, f i = g i) : σ.mvPolynomialIffHyperfilter f = σ.mvPolynomialIffHyperfilter g :=
  limsup_congr (h.mono fun _ h => by rw [h])
theorem affineHeightIdentity_12 (a : ι → σ.Q) {c : σ.Q} (hc : c ≠ 0) :
    ∀ᶠ i in σ.U, affineHeightImpl (fun j => σ.rep ((c • a) j) i) = affineHeightImpl fun j => σ.rep (a j) i :=
  ((eventually_all.2 fun j => σ.repIdentity c (a j)).and (σ.repIff c)).mono fun _ h =>
    (congrArg affineHeightImpl (funext h.1)).trans (affineHeightIdentity _ (mt h.2.1 hc))
theorem gamEqTor (a : ι → σ.Q) {c : σ.Q} (hc : c ≠ 0) : σ.gam (c • a) = σ.gam a := σ.limsupCongrMonoEq (σ.affineHeightIdentity_12 a hc)
theorem gamIdentity_6 {ι' : Type} [Fintype ι'] {a : ι → σ.Q} {b : ι' → σ.Q} (ha : a ≠ 0) (hb : b ≠ 0) :
    σ.gam (fun p : ι × ι' => a p.1 * b p.2) = σ.gam a + σ.gam b := by
  rw [gam, σ.limsupCongrMonoEq (((eventually_all.2 fun p : ι × ι' => σ.repIdentity (a p.1) (b p.2)).and ((σ.algebraMapNeZero_4 ha).and
    (σ.algebraMapNeZero_4 hb))).mono fun _ h => (congrArg affineHeightImpl (funext h.1)).trans (affineHeightIdentity_3 h.2.1 h.2.2)), gam, gam, limsupENNRealIdentity, limsupENNRealIdentity, limsupENNRealIdentity,
    ← limsupENNRealIdentity_3]
  simp only [ofReal_add (affineHeightNonneg _) (affineHeightNonneg _)]
theorem gamEqZero (c : σ.Q) : σ.gam (fun _ : ι => c) = 0 := by simp [gam, mvPolynomialIffHyperfilter, affineHeightEqZero]
section
variable {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (a : ι → Ω)
theorem valuationBound_26 (i : ι) : O.valuation (a i) ≤ valueGroupInProof O a := Finset.le_sup (f := fun i => O.valuation (a i)) (Finset.mem_univ i)
theorem valuationIdentity_39 : ∃ o : Option ι, valueGroupInProof O a = O.valuation (o.elim 0 a) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨none, by simp [valueGroupInProof]; rfl⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => O.valuation (a i)
  exact ⟨some j, hj⟩
theorem dBound (f : O.ValueGroup → O.ValueGroup) (pairIdentity : f 0 = 0) {d} (h : ∀ i, f (O.valuation (a i)) ≤ d) :
    f (valueGroupInProof O a) ≤ d := by
  obtain ⟨_ | j, e⟩ := valuationIdentity_39 O a <;> rw [e]
  exacts [by simp [pairIdentity], h j]
theorem valuationIdentity_49 (g : Ω) (a : ι → Ω) : valueGroupInProof O (g • a) = O.valuation g * valueGroupInProof O a :=
  le_antisymm (Finset.sup_le fun i _ => (map_mul _ g (a i)).trans_le (mul_le_mul_right (valuationBound_26 O a i) _))
    (dBound O a _ (mul_zero _) fun i => (map_mul _ g (a i)).ge.trans (valuationBound_26 O (g • a) i))
end
theorem affineHeightDistinct (b : ι → σ.Q) (n : ℕ) : ∃ (ι' : Type) (_ : Fintype ι') (b' : ι' → σ.Q), (∀ O, valueGroupInProof O b' = valueGroupInProof O b ^ n) ∧
    (b ≠ 0 → b' ≠ 0) ∧ ∀ᶠ i in σ.U, affineHeightImpl (fun j => σ.rep (b' j) i) = n * affineHeightImpl fun j => σ.rep (b j) i := by
  rcases eq_or_ne n 0 with rfl | h
  · exact ⟨Unit, inferInstance, fun _ => 1, fun O => by simp [valueGroupInProof], fun _ e => one_ne_zero (congrFun e ()),
      .of_forall fun i => by simp [affineHeightEqZero]⟩
  refine ⟨ι, inferInstance, fun j => b j ^ n, fun O => le_antisymm (Finset.sup_le fun i _ => (map_pow _ _ _).trans_le
    (pow_le_pow_left' (valuationBound_26 O b i) n)) (dBound O b (· ^ n) (zero_pow h) fun i => (map_pow _ _ _).ge.trans
      (valuationBound_26 O (fun j => b j ^ n) i)), fun h0 e => h0 (funext fun j => eq_zero_of_pow_eq_zero (congrFun e j)),
    (eventually_all.2 fun j => σ.repIdentity_10 (b j) n).mono fun i e => (congrArg affineHeightImpl (funext e)).trans (affineHeightIdentity_4 _ n)⟩

theorem overNeValuation (B : ℕ → σ.I → AlgebraicClosureCarrier → Prop) (h1 : ∀ N N', ∃ M, ∀ i a b, B N i a → B N' i b → B M i (a * b) ∧ B M i (a + b))
    (h2 : ∀ i a, B 1 i a ∨ B 1 i a⁻¹) (h3 : ∀ c, ∃ N, ∀ i, B N i c) : ∃ O : ValuationSubring σ.Q, Over AlgebraicClosureCarrier O ∧ ∀ x y, y ≠ 0 →
      (O.valuation x ≤ O.valuation y ↔ ∃ N, ∀ᶠ i in σ.U, B N i (σ.rep x i / σ.rep y i)) := by
  let A : Subalgebra AlgebraicClosureCarrier σ.Q :=
    { carrier := {a | ∃ N, ∀ᶠ i in σ.U, B N i (σ.rep a i)}
      mul_mem' := fun {a b} ⟨N, h⟩ ⟨N', h'⟩ => (h1 N N').imp fun M e => ((σ.repIdentity a b).and (h.and h')).mono fun i h =>
        h.1 ▸ (e i _ _ h.2.1 h.2.2).1
      add_mem' := fun {a b} ⟨N, h⟩ ⟨N', h'⟩ => (h1 N N').imp fun M e => ((σ.repIdentity_2 a b).and (h.and h')).mono fun i h =>
        h.1 ▸ (e i _ _ h.2.1 h.2.2).2
      algebraMap_mem' := fun c => (h3 c).imp fun N e => (σ.repEqC c).mono fun i h => h.symm ▸ e i }
  refine ⟨.ofSubring A.toSubring fun a => (Ultrafilter.eventually_or.1 ((σ.repIdentity_6 a).mono fun i h =>
    (h ▸ h2 i _ : B 1 i (σ.rep a i) ∨ B 1 i (σ.rep a⁻¹ i)))).imp (fun h => ⟨1, h⟩) fun h => ⟨1, h⟩, A.algebraMap_mem,
    fun x y hy => ?_⟩
  rw [← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 hy)), ← map_div₀, ValuationSubring.valuation_le_one_iff]
  refine exists_congr fun N => eventually_congr (((σ.repIdentity x y⁻¹).and (σ.repIdentity_6 y)).mono fun i h => ?_)
  rw [div_eq_mul_inv, h.1, h.2, div_eq_mul_inv]
theorem overIffRep (q : σ.I → TorCondition) : ∃ O : ValuationSubring σ.Q, Over AlgebraicClosureCarrier O ∧ ∀ x y, O.valuation x ≤ O.valuation y ↔
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ i in σ.U, (q i).v N * (q i).v (σ.rep x i) ≤ (q i).v (σ.rep y i) := by
  obtain ⟨O, h1, h2⟩ := σ.overNeValuation (fun N i a => 0 < N ∧ (N : AlgebraicClosureCarrier) * a ∈ (q i).1) (fun N N' => ⟨N * N', fun i a b h h' =>
    ⟨⟨mul_pos h.1 h'.1, by convert mul_mem h.2 h'.2 using 1; push_cast; ring⟩, mul_pos h.1 h'.1, by
      convert add_mem (mul_mem (_root_.natCast_mem _ N') h.2) (mul_mem (_root_.natCast_mem _ N) h'.2) using 1; push_cast; ring⟩⟩)
    (fun i a => by simpa using (q i).1.mem_or_inv_mem a) fun c => (finitePlaceEqAlgebraMap c).imp fun N h i => ⟨h.1, h.2 _⟩
  refine ⟨O, h1, fun x y => ?_⟩
  rcases eq_or_ne y 0 with rfl | hy
  · rw [map_zero, le_zero_iff, map_eq_zero]
    refine ⟨fun e => ⟨1, one_pos, by simp [e]⟩, fun ⟨N, hN, h⟩ => ?_⟩
    obtain ⟨i, a, b, c⟩ := (h.and (σ.repEqZero_2.and (σ.repIff x))).exists
    exact c.1 (by simpa [b, hN.ne'] using a)
  refine (h2 x y hy).trans (exists_congr fun N => ?_)
  rw [eventually_and, eventually_const]
  refine and_congr_right' (eventually_congr ((σ.repIff y).mono fun i h => ?_))
  rw [← ValuationSubring.valuation_le_one_iff, ← mul_div_assoc, map_div₀, map_mul,
    div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (mt h.1 hy)))]
theorem overIffRep_2 (v : σ.I → NumberField.InfinitePlace AlgebraicClosureCarrier) : ∃ O : ValuationSubring σ.Q, Over AlgebraicClosureCarrier O ∧ ∀ x y,
    O.valuation x ≤ O.valuation y ↔ ∃ N : ℕ, ∀ᶠ i in σ.U, v i (σ.rep x i) ≤ N * v i (σ.rep y i) := by
  obtain ⟨O, h1, h2⟩ := σ.overNeValuation (fun N i a => v i a ≤ N) (fun N N' => ⟨N * N' + (N + N'), fun i a b h h' => by
      push_cast
      exact ⟨(map_mul _ _ _).trans_le ((mul_le_mul h h' (apply_nonneg _ _) N.cast_nonneg).trans
        (le_add_of_nonneg_right (by positivity))), ((v i).1.add_le a b).trans ((add_le_add h h').trans
          (le_add_of_nonneg_left (by positivity)))⟩⟩)
    (fun i a => by
      rw [map_inv₀, Nat.cast_one]
      exact (le_total _ _).imp_right inv_le_one_of_one_le₀) fun c => by
      obtain ⟨C, hC⟩ := (Set.finite_range fun w : NumberField.InfinitePlace (modularFormCard.gen fun _ : Unit => c).F =>
        w ⟨c, modularFormCard.genMembership (fun _ => c) ()⟩).bddAbove
      exact ⟨⌈C⌉₊, fun i => (hC ⟨(v i).comap (algebraMap _ AlgebraicClosureCarrier), rfl⟩).trans (Nat.le_ceil C)⟩
  refine ⟨O, h1, fun x y => ?_⟩
  rcases eq_or_ne y 0 with rfl | hy
  · rw [map_zero, le_zero_iff, map_eq_zero]
    refine ⟨fun e => ⟨1, by simp [e]⟩, fun ⟨N, h⟩ => ?_⟩
    obtain ⟨i, a, b, c⟩ := (h.and (σ.repEqZero_2.and (σ.repIff x))).exists
    rw [b, map_zero, mul_zero] at a
    exact c.1 (not_not.1 fun e => (NumberField.InfinitePlace.pos_iff.2 e).not_ge a)
  refine (h2 x y hy).trans (exists_congr fun N => eventually_congr ((σ.repIff y).mono fun i h => ?_))
  rw [map_div₀, div_le_iff₀ (NumberField.InfinitePlace.pos_iff.2 (mt h.1 hy))]
theorem valuePos_187 {X : Type} (Ψ : ℕ → σ.I → X → Prop) (hm : ∀ N N' i x, N ∣ N' → 0 < N' → Ψ N i x → Ψ N' i x)
    (h : ∀ x : σ.I → X, ∃ N, 0 < N ∧ ∀ᶠ i in σ.U, Ψ N i (x i)) : ∃ N, 0 < N ∧ ∀ᶠ i in σ.U, ∀ x, Ψ N i x := by
  by_contra e
  obtain ⟨x, hx⟩ := σ.wittVector_3 (fun n i x => ¬ Ψ n.factorial i x) (fun n n' i x l => mt (hm _ _ i x
    (Nat.factorial_dvd_factorial l) n'.factorial_pos)) fun n =>
      (Ultrafilter.eventually_not.2 fun h => e ⟨_, n.factorial_pos, h⟩).mono fun i => not_forall.1
  obtain ⟨N, hN, h⟩ := h x
  obtain ⟨i, a, b⟩ := (h.and (hx N)).exists
  exact b (hm _ _ _ _ (Nat.dvd_factorial hN le_rfl) N.factorial_pos a)
theorem valuePos_231 (Ψ : ℕ → σ.I → ι → Prop) (hm : ∀ N N' i x, N ∣ N' → 0 < N' → Ψ N i x → Ψ N' i x)
    (h : ∀ j, ∃ N, 0 < N ∧ ∀ᶠ i in σ.U, Ψ N i j) : ∃ N, 0 < N ∧ ∀ᶠ i in σ.U, ∀ x, Ψ N i x := by
  choose N h0 h using h
  have p := Finset.prod_pos (s := Finset.univ) fun j _ => h0 j
  exact ⟨_, p, eventually_all.2 fun j => (h j).mono fun i => hm _ _ _ _ (Finset.dvd_prod_of_mem N (Finset.mem_univ j)) p⟩
theorem transfer {ι' B : Type} [Fintype ι'] [Fintype B] (a : ι → σ.Q) (b : ι' → σ.Q) (x : B → σ.Q)
    (h : ∀ O : ValuationSubring σ.Q, Over AlgebraicClosureCarrier O → ∃ β, valueGroupInProof O a ≤ O.valuation (x β) * valueGroupInProof O b) :
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ i in σ.U, (∀ v : NumberField.InfinitePlace AlgebraicClosureCarrier, ∃ β,
      ⨆ j, v (σ.rep (a j) i) ≤ N * (v (σ.rep (x β) i) * ⨆ j, v (σ.rep (b j) i))) ∧ ∀ O : TorCondition, ∃ β,
        O.v N * valueGroupInProof O.1 (fun j => σ.rep (a j) i) ≤ O.v (σ.rep (x β) i) * valueGroupInProof O.1 fun j => σ.rep (b j) i := by
  have memSupportIffCoeffSum : ∀ (O : TorCondition) {N N' : ℕ} {s t}, N ∣ N' → O.v N * s ≤ t → O.v N' * s ≤ t := fun O N _ s t ⟨k, e⟩ l => by
    rw [e, Nat.cast_mul, map_mul, mul_right_comm]
    exact (mul_le_of_le_one_right' ((O.1.valuation_le_one_iff _).2 (natCast_mem _ k))).trans l
  have auxTerm : ∀ {N N' : ℕ} {s t : ℝ}, N ≤ N' → 0 ≤ t → s ≤ N * t → s ≤ N' * t := fun d p l =>
    l.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 d) p)
  have nn : ∀ (v : NumberField.InfinitePlace AlgebraicClosureCarrier) c (y : ι' → AlgebraicClosureCarrier), 0 ≤ v c * ⨆ j, v (y j) := fun v c y =>
    mul_nonneg (apply_nonneg _ _) (Real.iSup_nonneg fun _ => apply_nonneg _ _)
  have h' : ∀ O, Over AlgebraicClosureCarrier O → ∃ (β : B) (o : Option ι'), ∀ j, O.valuation (a j) ≤ O.valuation (x β * o.elim 0 b) :=
    fun O hO => (h O hO).imp fun β l => (valuationIdentity_39 O b).imp fun o e j => (valuationBound_26 O a j).trans (by rwa [map_mul, ← e])
  obtain ⟨N, hN, h1⟩ := σ.valuePos_187 (fun N i (v : NumberField.InfinitePlace AlgebraicClosureCarrier) => ∃ β,
      ⨆ j, v (σ.rep (a j) i) ≤ N * (v (σ.rep (x β) i) * ⨆ j, v (σ.rep (b j) i)))
    (fun N N' i v d p => Exists.imp fun β => auxTerm (Nat.le_of_dvd p d) (nn _ _ _)) fun v => by
      obtain ⟨O, hO, e⟩ := σ.overIffRep_2 v
      obtain ⟨β, o, l⟩ := h' O hO
      refine (σ.valuePos_231 (fun N i j => v i (σ.rep (a j) i) ≤ N * v i (σ.rep (x β * o.elim 0 b) i))
        (fun N N' i v d p => auxTerm (Nat.le_of_dvd p d) (apply_nonneg _ _)) fun j => ((e _ _).1 (l j)).elim fun N q =>
          ⟨N + 1, N.succ_pos, q.mono fun i => auxTerm N.le_succ (apply_nonneg _ _)⟩).imp fun N => And.imp_right fun q => ?_
      filter_upwards [q, σ.repIdentity (x β) (o.elim 0 b), σ.repEqZero_2] with i q e1 e0
      refine ⟨β, Real.iSup_le (fun j => (q j).trans (mul_le_mul_of_nonneg_left ?_ N.cast_nonneg))
        (mul_nonneg N.cast_nonneg (nn _ _ _))⟩
      rw [e1, map_mul]
      rcases o with _ | j
      · simpa [e0] using nn _ _ _
      · exact mul_le_mul_of_nonneg_left (le_ciSup (f := fun j => v i (σ.rep (b j) i)) (Finite.bddAbove_range _) j)
          (apply_nonneg _ _)
  obtain ⟨N', hN', h2⟩ := σ.valuePos_187 (fun N i (O : TorCondition) => ∃ β,
      O.v N * valueGroupInProof O.1 (fun j => σ.rep (a j) i) ≤ O.v (σ.rep (x β) i) * valueGroupInProof O.1 fun j => σ.rep (b j) i)
    (fun N N' i O d _ => Exists.imp fun β => memSupportIffCoeffSum O d) fun v => by
      obtain ⟨O, hO, e⟩ := σ.overIffRep v
      obtain ⟨β, o, l⟩ := h' O hO
      refine (σ.valuePos_231 (fun N i j => (v i).v N * (v i).v (σ.rep (a j) i) ≤ (v i).v (σ.rep (x β * o.elim 0 b) i))
        (fun N N' i _ d _ => memSupportIffCoeffSum _ d) fun j => (e _ _).1 (l j)).imp fun N => And.imp_right fun q => ?_
      filter_upwards [q, σ.repIdentity (x β) (o.elim 0 b), σ.repEqZero_2] with i q e1 e0
      refine ⟨β, dBound _ _ _ (mul_zero _) fun j => (q j).trans ?_⟩
      rw [e1, map_mul]
      rcases o with _ | j
      · simp [e0]
      · exact mul_le_mul_right (valuationBound_26 _ (fun j => σ.rep (b j) i) j) _
  exact ⟨N * N', mul_pos hN hN', (h1.and h2).mono fun i q => ⟨fun v => (q.1 v).imp fun β =>
    auxTerm (Nat.le_mul_of_pos_right N hN') (nn _ _ _), fun O => (q.2 O).imp fun β => memSupportIffCoeffSum O (dvd_mul_left N' N)⟩⟩
theorem affineHeightBound_5 {ι' : Type} [Fintype ι'] (a : ι → σ.Q) (b : ι' → σ.Q) (ha : a ≠ 0) (p q : ℕ) {g : σ.Q} (hg : g ≠ 0)
    (h : ∀ O : ValuationSubring σ.Q, Over AlgebraicClosureCarrier O → O.valuation g * valueGroupInProof O a ^ p ≤ valueGroupInProof O b ^ q) :
    ∃ C : ℝ, ∀ᶠ i in σ.U, p * affineHeightImpl (fun j => σ.rep (a j) i) ≤ q * affineHeightImpl (fun j => σ.rep (b j) i) + C := by
  obtain ⟨τ, _, a', a1, a2, a3⟩ := σ.affineHeightDistinct a p
  obtain ⟨τ', _, b', b1Impl, -, b3Impl⟩ := σ.affineHeightDistinct b q
  obtain ⟨N, hN, ht⟩ := σ.transfer (g • a') b' (fun _ : Unit => 1) fun O hO =>
    ⟨(), by rw [valuationIdentity_49, a1, b1Impl, map_one, one_mul]; exact h O hO⟩
  refine ⟨2 * Real.log N, ?_⟩
  filter_upwards [ht, a3, b3Impl, σ.affineHeightIdentity_12 a' hg, σ.algebraMapNeZero_4 (smul_ne_zero hg (a2 ha)), σ.repEqOne] with i t e1 e2 e3Impl n e4
  have := eNNRealBound_6 (b := fun j => σ.rep (b' j) i) n genOneNeZeroGt 0 0 N hN (by simpa only [e4, pow_zero] using t.1)
    (by simpa only [e4, pow_zero] using t.2)
  simp only [Nat.cast_zero, zero_mul, add_zero] at this
  rwa [ofReal_le_ofReal_iff (add_nonneg (affineHeightNonneg _) (by positivity)), e3Impl, e1, e2] at this
theorem multiplicativeIff {ι' : Type} [Fintype ι'] (a : ι → σ.Q) (b : ι' → σ.Q) (ha : a ≠ 0) (p q : ℕ) {g : σ.Q} (hg : g ≠ 0)
    (h : ∀ O : ValuationSubring σ.Q, Over AlgebraicClosureCarrier O → O.valuation g * valueGroupInProof O a ^ p ≤ valueGroupInProof O b ^ q) :
    p * σ.gam a ≤ q * σ.gam b := (σ.affineHeightBound_5 a b ha p q hg h).elim fun _ h => by
  have := σ.eNNRealBound_3 p.cast_nonneg q.cast_nonneg h
  rwa [ofReal_natCast, ofReal_natCast] at this

section
variable {σ} {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (e : σ.Pt Ω)
theorem Pt.evalIdentity_13 (a : e.O) : e.val a = e.φ a := dif_pos a.2
theorem Pt.algebraMapInProof_2 {a b : Ω} (ha : a ∈ e.O) (hb : b ∈ e.O) : e.val (a * b) = e.val a * e.val b :=
  (e.evalIdentity_13 (⟨a, ha⟩ * ⟨b, hb⟩)).trans ((map_mul _ _ _).trans (by rw [← e.evalIdentity_13, ← e.evalIdentity_13]))
theorem Pt.addNePadicValRat {a b : Ω} (ha : a ∈ e.O) (hb : b ∈ e.O) : e.val (a + b) = e.val a + e.val b :=
  (e.evalIdentity_13 (⟨a, ha⟩ + ⟨b, hb⟩)).trans ((map_add _ _ _).trans (by rw [← e.evalIdentity_13, ← e.evalIdentity_13]))
theorem Pt.valuationEqUnder {a : Ω} (ha : a ∈ e.O) (n : ℕ) : e.val (a ^ n) = e.val a ^ n :=
  (e.evalIdentity_13 (⟨a, ha⟩ ^ n)).trans ((map_pow _ _ _).trans (by rw [← e.evalIdentity_13]))
theorem Pt.algebraMapEqC (c : AlgebraicClosureCarrier) : e.val (algebraMap AlgebraicClosureCarrier Ω c) = algebraMap AlgebraicClosureCarrier σ.Q c :=
  (e.evalIdentity_13 ⟨_, e.elimBound_3 c⟩).trans (e.const c)
theorem Pt.valuationIff_29 {a : Ω} (ha : a ∈ e.O) : e.val a ≠ 0 ↔ e.O.valuation a = 1 := by
  rw [e.evalIdentity_13 ⟨a, ha⟩, Ne, e.ker, not_lt]
  exact ⟨((e.O.valuation_le_one_iff a).2 ha).antisymm, Eq.ge⟩
theorem Pt.eqOrNeInvZeroEq {b : Ω} (h : e.O.valuation b = 1) : b⁻¹ ∈ e.O ∧ e.val b⁻¹ = (e.val b)⁻¹ := by
  have m : b⁻¹ ∈ e.O := (e.O.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])
  refine ⟨m, eq_inv_of_mul_eq_one_left ?_⟩
  rw [← e.algebraMapInProof_2 m ((e.O.valuation_le_one_iff _).1 h.le), inv_mul_cancel₀ ((map_ne_zero _).1 (h.trans_ne one_ne_zero))]
  exact (e.evalIdentity_13 1).trans (map_one _)
theorem Pt.powIdentity_124 {a b : Ω} (ha : a ∈ e.O) (hb : b ∈ e.O) (c : AlgebraicClosureCarrier) : e.val (a + b) = e.val a + e.val b ∧
    e.val (a * b) = e.val a * e.val b ∧ e.val (c • a) = algebraMap AlgebraicClosureCarrier σ.Q c * e.val a ∧ (e.val a ≠ 0 ↔ e.O.valuation a = 1) ∧
    ∀ n : ℤ, e.O.valuation b = 1 → a * b ^ n ∈ e.O ∧ e.val (a * b ^ n) = e.val a * e.val b ^ n := by
  refine ⟨e.addNePadicValRat ha hb, e.algebraMapInProof_2 ha hb, by rw [Algebra.smul_def, e.algebraMapInProof_2 (e.elimBound_3 c) ha, e.algebraMapEqC], e.valuationIff_29 ha,
    fun n h => ?_⟩
  obtain ⟨m, q⟩ := e.eqOrNeInvZeroEq h
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, zpow_natCast, e.algebraMapInProof_2 ha (pow_mem hb n), e.valuationEqUnder hb]
    exact ⟨mul_mem ha (pow_mem hb n), rfl⟩
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow, e.algebraMapInProof_2 ha (pow_mem m n), e.valuationEqUnder m, q]
    exact ⟨mul_mem ha (pow_mem m n), rfl⟩
theorem Pt.mvPolynomialIdentity_3 {τ : Type} {y : τ → Ω} (hy : ∀ i, y i ∈ e.O) (P : MvPolynomial τ AlgebraicClosureCarrier) :
    aeval y P ∈ e.O ∧ e.val (aeval y P) = aeval (e.val ∘ y) P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C, aeval_C]; exact ⟨e.elimBound_3 c, e.algebraMapEqC c⟩
  | add p q hp hq => rw [map_add, map_add, e.addNePadicValRat hp.1 hq.1, hp.2, hq.2]; exact ⟨add_mem hp.1 hq.1, rfl⟩
  | mul_X p j hp => rw [map_mul, map_mul, aeval_X, aeval_X, e.algebraMapInProof_2 hp.1 (hy j), hp.2]; exact ⟨mul_mem hp.1 (hy j), rfl⟩
theorem Pt.toRingHomEqAlgebraMap (E : IntermediateField AlgebraicClosureCarrier Ω) (h : ∀ a ∈ E, a ∈ e.O) :
    ∃ ψ : E →ₐ[AlgebraicClosureCarrier] σ.Q, ∀ a : E, ψ a = e.val a := ⟨⟨e.φ.comp ((algebraMap E Ω).codRestrict e.O fun a => h a a.2), e.const⟩,
    fun a => (e.evalIdentity_13 ⟨a, h a a.2⟩).symm⟩
theorem Pt.comp (O : ValuationSubring σ.Q) (hO : Over AlgebraicClosureCarrier O) : ∃ O' : ValuationSubring Ω, Over AlgebraicClosureCarrier O' ∧
    ∀ a b, a ∈ e.O → e.O.valuation b = 1 →
      (O'.valuation a ≤ O'.valuation b ↔ O.valuation (e.val a) ≤ O.valuation (e.val b)) := by
  have m : ∀ a, a ∈ (O.toSubring.comap e.φ).map e.O.subtype ↔ a ∈ e.O ∧ e.val a ∈ O := fun a =>
    ⟨fun ⟨b, h1, h2⟩ => h2 ▸ ⟨b.2, (e.evalIdentity_13 b).symm ▸ h1⟩, fun h => ⟨⟨a, h.1⟩, (e.evalIdentity_13 ⟨a, h.1⟩ ▸ h.2 :), rfl⟩⟩
  have t : ∀ a ∈ e.O, (a ∈ e.O ∧ e.val a ∈ O) ∨ (a⁻¹ ∈ e.O ∧ e.val a⁻¹ ∈ O) := fun a ha => by
    by_cases h : e.val a = 0
    · exact .inl ⟨ha, h ▸ zero_mem O⟩
    obtain ⟨h1, h2⟩ := e.eqOrNeInvZeroEq ((e.valuationIff_29 ha).1 h)
    exact (O.mem_or_inv_mem _).imp (And.intro ha) fun q => ⟨h1, h2 ▸ q⟩
  refine ⟨.ofSubring ((O.toSubring.comap e.φ).map e.O.subtype) fun a => ?_, fun c => (m _).2 ⟨e.elimBound_3 c, e.algebraMapEqC c ▸ hO c⟩,
    fun a b ha hb => ?_⟩
  · rw [m, m]
    exact (e.O.mem_or_inv_mem a).elim (t a) fun h => by simpa only [inv_inv] using (t _ h).symm
  · obtain ⟨h1, h2⟩ := e.eqOrNeInvZeroEq hb
    rw [← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).1 (hb.trans_ne one_ne_zero)))), ← map_div₀,
      ← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((e.valuationIff_29 ((e.O.valuation_le_one_iff _).1 hb.le)).2 hb))), ← map_div₀,
      ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, div_eq_mul_inv, div_eq_mul_inv, ← h2,
      ← e.algebraMapInProof_2 ha h1]
    exact (m _).trans (and_iff_right (mul_mem ha h1))
end
end UltrafilterTendstoAtTopRepData

end
end ValuationHeightToolkit
