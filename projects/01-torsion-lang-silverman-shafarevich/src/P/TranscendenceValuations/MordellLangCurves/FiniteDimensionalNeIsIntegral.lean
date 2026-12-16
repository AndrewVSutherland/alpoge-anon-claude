import P.TranscendenceValuations.UltraproductPlaces.SubringMapsCondition
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit
open MvPolynomial IntermediateField Filter FunctionFieldHeights ENNReal
noncomputable section

namespace UltrafilterTendstoAtTopRepData
variable (σ : UltrafilterTendstoAtTopRepData) {ι : Type} [Fintype ι]
def arithmeticActionSubring : Type := {q : σ.I → TorCondition // ∀ N : ℕ, 0 < N → ∀ᶠ i in σ.U, (q i).v N = 1}
def valuationSubringInProof_7 (q : σ.arithmeticActionSubring) : ValuationSubring σ.Q := (σ.overIffRep q.1).choose
theorem overValuationSubring (q : σ.arithmeticActionSubring) : Over AlgebraicClosureCarrier (σ.valuationSubringInProof_7 q) := (σ.overIffRep q.1).choose_spec.1
theorem valuationSubringIffRep_2 (q : σ.arithmeticActionSubring) (x y : σ.Q) : (σ.valuationSubringInProof_7 q).valuation x ≤ (σ.valuationSubringInProof_7 q).valuation y ↔
    ∀ᶠ i in σ.U, (q.1 i).v (σ.rep x i) ≤ (q.1 i).v (σ.rep y i) := ((σ.overIffRep q.1).choose_spec.2 x y).trans ⟨fun ⟨N, hN, h⟩ =>
    (h.and (q.2 N hN)).mono fun i h => by simpa [h.2] using h.1, fun h => ⟨1, one_pos, by simpa using h⟩⟩
theorem valuationSubringIffRep (q : σ.arithmeticActionSubring) (x : σ.Q) : ((σ.valuationSubringInProof_7 q).valuation x = 1 ↔ ∀ᶠ i in σ.U, (q.1 i).v (σ.rep x i) = 1) ∧
    ((σ.valuationSubringInProof_7 q).valuation x < 1 ↔ ∀ᶠ i in σ.U, (q.1 i).v (σ.rep x i) < 1) ∧
    (x ∈ σ.valuationSubringInProof_7 q ↔ ∀ᶠ i in σ.U, σ.rep x i ∈ (q.1 i).1) := by
  have h1 : (σ.valuationSubringInProof_7 q).valuation x ≤ 1 ↔ ∀ᶠ i in σ.U, (q.1 i).v (σ.rep x i) ≤ 1 := by
    rw [← map_one (σ.valuationSubringInProof_7 q).valuation, valuationSubringIffRep_2]
    exact eventually_congr (σ.repEqOne.mono fun i h => by rw [h, map_one])
  have h2 : 1 ≤ (σ.valuationSubringInProof_7 q).valuation x ↔ ∀ᶠ i in σ.U, 1 ≤ (q.1 i).v (σ.rep x i) := by
    rw [← map_one (σ.valuationSubringInProof_7 q).valuation, valuationSubringIffRep_2]
    exact eventually_congr (σ.repEqOne.mono fun i h => by rw [h, map_one])
  refine ⟨by simp only [le_antisymm_iff, eventually_and, h1, h2], by simp only [← not_le, h2, Ultrafilter.eventually_not], ?_⟩
  simpa only [ValuationSubring.valuation_le_one_iff] using h1
theorem valueGroupEqValuationSubring (q : σ.arithmeticActionSubring) (a : ι → σ.Q) : ∃ x, valueGroupInProof (σ.valuationSubringInProof_7 q) a = (σ.valuationSubringInProof_7 q).valuation x ∧
    ∀ᶠ i in σ.U, valueGroupInProof (q.1 i).1 (fun j => σ.rep (a j) i) = (q.1 i).v (σ.rep x i) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, by simp [valueGroupInProof]; rfl, σ.repEqZero_2.mono fun i h => by simp [valueGroupInProof, h]; rfl⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => (σ.valuationSubringInProof_7 q).valuation (a j)
  exact ⟨a j, le_antisymm (Finset.sup_le fun j _ => hj j)
    (Finset.le_sup (f := fun j => (σ.valuationSubringInProof_7 q).valuation (a j)) (Finset.mem_univ j)),
    (eventually_all.2 fun j' => (σ.valuationSubringIffRep_2 q _ _).1 (hj j')).mono fun i h => le_antisymm (Finset.sup_le fun j _ => h j)
      (Finset.le_sup (f := fun j => (q.1 i).v (σ.rep (a j) i)) (Finset.mem_univ j))⟩
theorem valueGroupIff_2 {ι' : Type} [Fintype ι'] (q : σ.arithmeticActionSubring) (a : ι → σ.Q) (b : ι' → σ.Q) (x : σ.Q) :
    valueGroupInProof (σ.valuationSubringInProof_7 q) a ≤ (σ.valuationSubringInProof_7 q).valuation x * valueGroupInProof (σ.valuationSubringInProof_7 q) b ↔ ∀ᶠ i in σ.U,
      valueGroupInProof (q.1 i).1 (fun j => σ.rep (a j) i) ≤ (q.1 i).v (σ.rep x i) * valueGroupInProof (q.1 i).1 fun j => σ.rep (b j) i := by
  obtain ⟨a', h1, h2⟩ := σ.valueGroupEqValuationSubring q a
  obtain ⟨b', h3, h4⟩ := σ.valueGroupEqValuationSubring q b
  rw [h1, h3, ← map_mul, valuationSubringIffRep_2]
  exact eventually_congr ((h2.and (h4.and (σ.repIdentity x b'))).mono fun i h => by rw [h.1, h.2.1, h.2.2, map_mul])
def intermediateFieldRep (q : σ.arithmeticActionSubring) : σ.Q := ((fun i => ((q.1 i).subMemSubmodule : AlgebraicClosureCarrier) : σ.I → AlgebraicClosureCarrier) : σ.Q)
theorem repIff_4 (q : σ.arithmeticActionSubring) : ∃ E : IntermediateField AlgebraicClosureCarrier σ.Q, ∀ a, a ∈ E ↔ ∀ᶠ i in σ.U, σ.rep a i ∈ (q.1 i).subfieldInProof_2 := ⟨{
    carrier := {a | ∀ᶠ i in σ.U, σ.rep a i ∈ (q.1 i).subfieldInProof_2}
    mul_mem' := fun {a b} ha hb => ((σ.repIdentity a b).and (Eventually.and ha hb)).mono fun i h => h.1 ▸ mul_mem h.2.1 h.2.2
    add_mem' := fun {a b} ha hb => ((σ.repIdentity_9 a b 0 0).and (Eventually.and ha hb)).mono fun i h =>
      h.1.1 ▸ add_mem h.2.1 h.2.2
    algebraMap_mem' := fun c => (aMemSubfield_3 c).elim fun N hN => ((σ.repIdentity_9 0 0 c 0).and (q.2 N hN.1)).mono fun i h =>
      h.1.2.2.2.2.1.symm ▸ hN.2 _ h.2
    inv_mem' := fun a ha => ((σ.repIdentity_9 a a 0 0).and ha).mono fun i h => h.1.2.2.1 ▸ inv_mem h.2 }, fun _ => Iff.rfl⟩
def intermediateFieldInProof_119 (q : σ.arithmeticActionSubring) : IntermediateField AlgebraicClosureCarrier σ.Q := (σ.repIff_4 q).choose
theorem intermediateFieldIffRep (q : σ.arithmeticActionSubring) (a) : a ∈ σ.intermediateFieldInProof_119 q ↔ ∀ᶠ i in σ.U, σ.rep a i ∈ (q.1 i).subfieldInProof_2 := (σ.repIff_4 q).choose_spec a
def matrixInProof_133 (s : Set σ.arithmeticActionSubring) : ℝ≥0∞ :=
  ⨅ (T : σ.I → Set TorCondition) (_ : ∀ q ∈ s, ∀ᶠ i in σ.U, q.1 i ∈ T i), σ.limsupENNReal fun i => mvPolynomialEqSubtype (T i)
theorem matrixLeLimsupENNReal {s : Set σ.arithmeticActionSubring} (T : σ.I → Set TorCondition) (h : ∀ q ∈ s, ∀ᶠ i in σ.U, q.1 i ∈ T i) :
    σ.matrixInProof_133 s ≤ σ.limsupENNReal fun i => mvPolynomialEqSubtype (T i) := iInf₂_le T h
theorem limsupENNRealLeMatrix {s : Set σ.arithmeticActionSubring} (T : σ.I → Set TorCondition) (h : ∀ q : σ.arithmeticActionSubring, (∀ᶠ i in σ.U, q.1 i ∈ T i) → q ∈ s) :
    (σ.limsupENNReal fun i => mvPolynomialEqSubtype (T i)) ≤ σ.matrixInProof_133 s := by
  refine le_iInf₂ fun T' hT' => ?_
  by_cases e : ∀ n : ℕ, ∀ᶠ i in σ.U, ∃ O : TorCondition, O ∈ T i ∧ O ∉ T' i ∧ ∀ N : ℕ, 0 < N → N ≤ n → O.v N = 1
  · obtain ⟨q, hq⟩ := σ.wittVector_3 _ (fun n n' i O l h => ⟨h.1, h.2.1, fun N h0 hN => h.2.2 N h0 (hN.trans l)⟩) e
    obtain ⟨i, h1, h2⟩ := ((hq 0).and (hT' _ (h ⟨q, fun N hN => (hq N).mono fun i h => h.2.2 N hN le_rfl⟩
      ((hq 0).mono fun i h => h.1)))).exists
    exact (h1.2.1 h2).elim
  obtain ⟨n, hn⟩ := not_forall.1 e
  refine (σ.limsupENNRealBound (g := fun i => mvPolynomialEqSubtype (T' i) + mvPolynomialEqSubtype {O | O.v (n.factorial : AlgebraicClosureCarrier) ≠ 1})
    ((Ultrafilter.eventually_not.2 hn).mono fun i h => (iInfMonoLe fun O hO => ?_).trans (unionLeAdd_2 _ _))).trans_eq ?_
  · refine or_iff_not_imp_left.2 fun h' e => h ⟨O, hO, h', fun N h0 hN => ?_⟩
    exact ((O.1.valuation_le_one_iff _).2 (natCast_mem _ N)).eq_or_lt.resolve_right fun l =>
      ((O.primeIff.2 _).2 (((O.primeIff.2 N).1 l).trans (Nat.dvd_factorial h0 hN))).ne e
  · rw [limsupENNRealIdentity_3, σ.limsupENNRealEqZero (topDistinct_5 n.factorial_pos), add_zero]
theorem matrixEqZero_67 : σ.matrixInProof_133 ∅ = 0 := le_zero_iff.1 ((σ.matrixLeLimsupENNReal (fun _ => ∅) fun _ h => h.elim).trans_eq
  (by rw [emptyEqZero_6]; exact σ.limsupENNRealEqZero ENNReal.zero_ne_top))
theorem matrixBound_72 (s s' : Set σ.arithmeticActionSubring) (h : s ⊆ s') : σ.matrixInProof_133 s ≤ σ.matrixInProof_133 s' := le_iInf₂ fun T hT => σ.matrixLeLimsupENNReal T fun q hq => hT q (h hq)
theorem matrixBound_71 (s s' : Set σ.arithmeticActionSubring) : σ.matrixInProof_133 (s ∪ s') ≤ σ.matrixInProof_133 s + σ.matrixInProof_133 s' := by
  conv_rhs => simp only [matrixInProof_133, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf₂ fun T' h' => le_iInf₂ fun T h => (σ.matrixLeLimsupENNReal (fun i => T i ∪ T' i) fun q hq => hq.elim
    (fun e => (h q e).mono fun _ => .inl) fun e => (h' q e).mono fun _ => .inr).trans ?_
  rw [← limsupENNRealIdentity_3]
  exact σ.limsupENNRealBound (.of_forall fun i => unionLeAdd_2 _ _)
theorem matrixIdentity_1123 (a : σ.Q) : σ.matrixInProof_133 {q | a ∉ σ.intermediateFieldInProof_119 q} = σ.hasDerivAtEqEta a := by
  have e : ∀ q : σ.arithmeticActionSubring, a ∉ σ.intermediateFieldInProof_119 q ↔ ∀ᶠ i in σ.U, q.1 i ∈ {O : TorCondition | σ.rep a i ∉ O.subfieldInProof_2} := fun q =>
    (not_congr (σ.intermediateFieldIffRep q a)).trans Ultrafilter.eventually_not.symm
  rw [hasDerivAtEqEta, limsupENNRealIdentity]
  simp only [eNNRealEqSubfield]
  exact le_antisymm (σ.matrixLeLimsupENNReal _ fun q => (e q).1) (σ.limsupENNRealLeMatrix _ fun q => (e q).2)
theorem repIdentity_21 (q : σ.arithmeticActionSubring) : ∀ᶠ i in σ.U, σ.rep (σ.intermediateFieldRep q) i = (q.1 i).subMemSubmodule := σ.repIdentity_4 _
theorem valuationSubringBound_3 (q : σ.arithmeticActionSubring) : σ.intermediateFieldRep q ≠ 0 ∧ (σ.valuationSubringInProof_7 q).valuation (σ.intermediateFieldRep q) < 1 ∧
    ∀ a ∈ σ.intermediateFieldInProof_119 q, (σ.valuationSubringInProof_7 q).valuation a < 1 → (σ.valuationSubringInProof_7 q).valuation a ≤ (σ.valuationSubringInProof_7 q).valuation (σ.intermediateFieldRep q) := by
  refine ⟨fun e => ?_, (σ.valuationSubringIffRep q _).2.1.2 ((σ.repIdentity_21 q).mono fun i h => h ▸ ((q.1 i).primeIff.2 _).2 dvd_rfl),
    fun a ha h => (σ.valuationSubringIffRep_2 q _ _).2 (((σ.repIdentity_21 q).and (((σ.intermediateFieldIffRep q a).1 ha).and ((σ.valuationSubringIffRep q _).2.1.1 h))).mono
      fun i h => h.1 ▸ (q.1 i).aMemSubfield.1 _ h.2.1 h.2.2)⟩
  obtain ⟨i, h1, h2⟩ := ((σ.repIdentity_21 q).and σ.repEqZero_2).exists
  exact Nat.cast_ne_zero.2 (q.1 i).primeIff.1.ne_zero (by rw [← h1, e, h2])
theorem aMemIntermediateField_5 (q : σ.arithmeticActionSubring) (χ : Polynomial σ.Q) (a) (hm : χ.Monic) (hc : ∀ i, χ.coeff i ∈ σ.intermediateFieldInProof_119 q ∧ χ.coeff i ∈ σ.valuationSubringInProof_7 q)
    (h0 : χ.eval a = 0) (h1 : (σ.valuationSubringInProof_7 q).valuation (χ.derivative.eval a) = 1) : a ∈ σ.intermediateFieldInProof_119 q := by
  obtain ⟨p, h2, h3⟩ := σ.polynomialEqEval_10 χ
  have h4 := (eventually_all_finset χ.support).2 fun n _ =>
    ((σ.intermediateFieldIffRep q _).1 (hc n).1).and ((σ.valuationSubringIffRep q _).2.2.1 (hc n).2)
  refine (σ.intermediateFieldIffRep q a).2 ?_
  filter_upwards [h2, h3 a, h4, (σ.valuationSubringIffRep q _).1.1 h1, σ.repEqOne, σ.repEqZero_2] with i h2 h3 h4 h5 e1 e0
  refine (q.1 i).aMemSubfield.2 (p i) _ ?_ (fun n => ?_) (by rw [← h3.1, h0, e0]) (h3.2 ▸ h5)
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, h2.1]
    rcases h2.2 χ.natDegree with h | h <;> rw [hm.coeff_natDegree] at h
    exacts [(one_ne_zero h.2).elim, h.2.trans e1]
  · rcases h2.2 n with h | h
    exacts [h.1 ▸ ⟨zero_mem _, zero_mem _⟩, h.2 ▸ h4 n h.1]
theorem IntermediateFieldFiniteDimensional.aIdentity {σ : UltrafilterTendstoAtTopRepData} {a : σ.Q} {D : ℕ} (h : σ.IntermediateFieldFiniteDimensional a D) : 1 ≤ D := h.exists.elim fun _ h =>
  (minpoly.natDegree_pos (Algebra.IsAlgebraic.isAlgebraic _).isIntegral).trans_le h
theorem andUltrafilter (Φ : σ.I → ℕ → Prop) (h0 : ∀ᶠ i in σ.U, Φ i 0)
    (h : ∀ m : σ.I → ℕ, (∀ᶠ i in σ.U, Φ i (m i)) → ∀ᶠ i in σ.U, Φ i (m i + 1)) (n : σ.I → ℕ) :
    ∀ᶠ i in σ.U, Φ i (n i) := by
  by_contra e
  have : ∀ᶠ i in σ.U, ∃ m, Φ i m ∧ ¬ Φ i (m + 1) := (h0.and (Ultrafilter.eventually_not.2 e)).mono fun i h =>
    by_contra fun e => h.2 (Nat.rec h.1 (fun m hm => by_contra fun e' => e ⟨m, hm, e'⟩) (n i))
  obtain ⟨m, hm⟩ := this.choice
  exact ((h m (hm.mono fun _ h => h.1)).and hm).exists.elim fun _ h => h.2.2 h.1
theorem _root_.ValuationHeightToolkit.Over.valuationEqOne_97 {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {O : ValuationSubring Ω} (h : Over k O)
    {c : k} (hc : c ≠ 0) : O.valuation (algebraMap k Ω c) = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff _).2 (h c)) ?_
  have := (O.valuation_le_one_iff _).2 (h c⁻¹)
  rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).2 hc)))] at this
theorem _root_.ValuationHeightToolkit.Over.isPrimeLeValuation {k Ω τ : Type} [Field k] [Field Ω] [Algebra k Ω] {O : ValuationSubring Ω} (h : Over k O)
    {y : τ → Ω} (hy : ∀ i, y i ∈ O) : ∃ p : Ideal (MvPolynomial τ k), p.IsPrime ∧ ∀ P, O.valuation (aeval y P) ≤ 1 ∧
      (P ∈ p ↔ O.valuation (aeval y P) < 1) ∧ (P ∉ p ↔ O.valuation (aeval y P) = 1) := by
  have m : ∀ P : MvPolynomial τ k, aeval y P ∈ O := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => rw [aeval_C]; exact h c
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy i)
  refine ⟨(IsLocalRing.maximalIdeal O).comap ((aeval y : _ →ₐ[k] Ω).toRingHom.codRestrict O m), inferInstance, fun P => ?_⟩
  have l := (O.valuation_le_one_iff _).2 (m P)
  have e := O.valuation_lt_one_iff ⟨_, m P⟩
  exact ⟨l, e, (not_congr e).trans (not_lt.trans ⟨l.antisymm, fun e => e.ge⟩)⟩
theorem repEqPow_2 (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (x) (n : σ.I → ℕ) : ∀ᶠ i in σ.U, (fun j => σ.rep (σ.fixedFieldMemIcc S x n j) i) = S.eNNRealIdentity^[n i] x :=
  (eventually_all.2 fun j => σ.repIdentity_4 fun i => S.eNNRealIdentity^[n i] x j).mono fun _ h => funext h
theorem valueGroupEqOne_2 (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (x) (n : σ.I → ℕ) (q : σ.arithmeticActionSubring) (hx : S.OverValuationCondition_2 x) : valueGroupInProof (σ.valuationSubringInProof_7 q) (σ.fixedFieldMemIcc S x n) = 1 := by
  have e : ∀ m, valueGroupInProof (σ.valuationSubringInProof_7 q) (σ.fixedFieldMemIcc S x m) = 1 ↔ ∀ᶠ i in σ.U, valueGroupInProof (q.1 i).1 (S.eNNRealIdentity^[m i] x) = 1 := fun m => by
    obtain ⟨a, h1, h2⟩ := σ.valueGroupEqValuationSubring q (σ.fixedFieldMemIcc S x m)
    rw [h1, (σ.valuationSubringIffRep q a).1]
    exact eventually_congr ((h2.and (σ.repEqPow_2 S x m)).mono fun i h => by rw [← h.1, h.2])
  refine (e n).2 (σ.andUltrafilter (fun i m => valueGroupInProof (q.1 i).1 (S.eNNRealIdentity^[m] x) = 1) ((e fun _ => 0).1 ?_) (fun m h =>
    (e fun i => m i + 1).1 ?_) n)
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 (S.mvPolynomialDistinct_7 hx 0)
    exact le_antisymm (Finset.sup_le fun j _ => ((σ.valuationSubringInProof_7 q).valuation_le_one_iff _).2 (σ.overValuationSubring q (x j)))
      (((σ.overValuationSubring q).valuationEqOne_97 hj).ge.trans (Finset.le_sup (f := fun j => (σ.valuationSubringInProof_7 q).valuation (σ.fixedFieldMemIcc S x (fun _ => 0) j))
        (Finset.mem_univ j)))
  · rw [← addIdentity_375, (S.inlIdentity_15 (σ.subringInProof_269 S hx.1 m) _ (σ.overValuationSubring q)).1, (e m).2 h, one_pow]
theorem valuationSubringEqOne_4 (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (x) (n : σ.I → ℕ) (D) (q : σ.arithmeticActionSubring) (hx : S.OverValuationCondition_2 x) (hD : S.IsPrimeTrdegCondition D) (h : S.PushLamCondition D) :
    ∃ P ∈ D, (σ.valuationSubringInProof_7 q).valuation (aeval (σ.fixedFieldMemIcc S x n) P) = 1 := by
  have hS : S.lamInProof := fun p hp h => (Nat.cast_ne_zero.2 hp.ne_zero h).elim
  choose G hG using fun D : Ideal S.R => (IsNoetherian.noetherian D : D.FG)
  choose p hp hp' using fun m => (σ.overValuationSubring q).isPrimeLeValuation (y := σ.fixedFieldMemIcc S x m) fun j => ((σ.valuationSubringInProof_7 q).valuation_le_one_iff _).1
    ((Finset.le_sup (f := fun j => (σ.valuationSubringInProof_7 q).valuation (σ.fixedFieldMemIcc S x m j)) (Finset.mem_univ j)).trans_eq (σ.valueGroupEqOne_2 S x m q hx))
  have e : ∀ m, (∀ D ∈ {D | S.IsPrimeTrdegCondition D ∧ S.PushLamCondition D}, ¬ D ≤ p m) ↔ ∀ᶠ i in σ.U, ∀ D ∈ {D | S.IsPrimeTrdegCondition D ∧ S.PushLamCondition D},
      ∃ P ∈ (G D : Set S.R), (q.1 i).v (aeval (S.eNNRealIdentity^[m i] x) P) = 1 := fun m => by
    rw [eventually_all_finite (S.biUnionFiniteIio hS)]
    refine forall₂_congr fun D _ => ?_
    rw [Ultrafilter.eventually_exists_mem_iff (G D).finite_toSet]
    conv_lhs => rw [← hG D, Submodule.span_le, Set.not_subset]
    refine exists_congr fun P => and_congr_right' (((hp' m P).2.2.trans (σ.valuationSubringIffRep q _).1).trans (eventually_congr ?_))
    exact ((σ.repEqAeval _ P).and (σ.repEqPow_2 S x m)).mono fun i h => by rw [h.1, h.2]
  have := (e n).2 (σ.andUltrafilter (fun i m => ∀ D ∈ {D | S.IsPrimeTrdegCondition D ∧ S.PushLamCondition D}, ∃ P ∈ (G D : Set S.R),
    (q.1 i).v (aeval (S.eNNRealIdentity^[m] x) P) = 1) ((e fun _ => 0).1 fun D hD l => ?_) (fun m h =>
      (e fun i => m i + 1).1 fun D hD l => ?_) n) D ⟨hD, h⟩
  · obtain ⟨P, h1, h2⟩ := Set.not_subset.1 this
    exact ⟨P, h1, (hp' n P).2.2.1 h2⟩
  · obtain ⟨P, h1, h2⟩ := S.evalNeZero_39 hx hD.1 hD.2
    refine (hp' _ P).2.2.2 ?_ (l h1)
    rw [← (σ.overValuationSubring q).valuationEqOne_97 h2]
    exact congrArg _ (comp_aeval_apply x (Algebra.ofId AlgebraicClosureCarrier σ.Q) P).symm
  · obtain ⟨D', h1, h2, h3⟩ := S.pBound_10 hS (hp m) (fun P hP => (hp' m P).2.1.2 (by
      rw [RingHom.mem_ker.1 (σ.subringInProof_269 S hx.1 m hP), map_zero]; exact zero_lt_one)) hD.1 hD.2 fun P hP =>
        Ideal.mem_comap.2 ((hp' m _).2.1.2 (by
          rw [aeval_bind₁]; exact (congrArg (fun y => (σ.valuationSubringInProof_7 q).valuation (aeval y P)) (σ.addIdentity_375 S x m)).trans_lt
            ((hp' _ P).2.1.1 (l hP))))
    exact (e m).2 h D' ⟨h1, h2⟩ h3

section
variable {ι' B κ : Type} [Fintype ι'] [Fintype B] [Fintype κ]
def RepMonoCondition (j : B → σ.Q) (u : B → κ → σ.Q) (c : ℝ≥0∞) : Prop := ∃ f : σ.I → ℝ,
  (∀ᶠ i in σ.U, LogFinrankCondition_4 (fun β => σ.rep (j β) i) (fun β k => σ.rep (u β k) i) (f i)) ∧ σ.mvPolynomialIffHyperfilter f ≤ c
theorem monoENNRealGt : σ.RepMonoCondition (fun _ : Unit => 1) (fun _ (_ : Unit) => 1) 0 := ⟨fun _ => 0, σ.repEqOne.mono fun i h => by simpa only [h] using genOneNeZeroGt,
  by simp [mvPolynomialIffHyperfilter]⟩
theorem wittVectorRep {j : B → σ.Q} {u : B → κ → σ.Q} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ ε : ℝ, 0 < ε → σ.RepMonoCondition j u (ENNReal.ofReal ε * c)) : σ.RepMonoCondition j u 0 := by
  obtain ⟨f, hf⟩ := σ.wittVector_3 (fun n i (x : ℝ) => LogFinrankCondition_4 (fun β => σ.rep (j β) i) (fun β k => σ.rep (u β k) i) x ∧
    ∀ m ≤ n, (m + 1 : ℝ) * x ≤ 1 * σ.J i + 0) (fun n n' i x l h => ⟨h.1, fun m hm => h.2 m (hm.trans l)⟩) fun n => by
      have c0 := c.toReal_nonneg
      obtain ⟨f, h1, h2⟩ := h (1 / ((n + 1) * (c.toReal + 1))) (by positivity)
      have h3 : σ.mvPolynomialIffHyperfilter f < ENNReal.ofReal (1 / (n + 1)) := h2.trans_lt (by
        conv_lhs => rw [← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal c0]
        rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [n.cast_nonneg (α := ℝ)])
      filter_upwards [h1, σ.mulBoundInProof_111 h3, σ.tendstoGtHyperfilter.eventually_ge_atTop 0] with i h1 h3 h4
      refine ⟨f i, h1, fun m hm => ?_⟩
      have : (m + 1 : ℝ) * (1 / (n + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; exact_mod_cast Nat.succ_le_succ hm
      nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ m + 1)]
  refine ⟨f, (hf 0).mono fun _ h => h.1, not_lt.1 fun l => ?_⟩
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt l.ne' ENNReal.one_ne_top
  have := σ.eNNRealBound_3 (by positivity) zero_le_one ((hf n).mono fun _ h => h.2 n le_rfl)
  rw [oneIdentity_32, ENNReal.ofReal_one, one_mul] at this
  refine hn.not_ge (le_trans (mul_le_mul_left ?_ _) this)
  rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (by linarith)
theorem gamBound_2 {a : ι → σ.Q} (b : ι' → σ.Q) (ha : a ≠ 0) {j : B → σ.Q} {u : B → κ → σ.Q} {c : ℝ≥0∞}
    (hc : σ.RepMonoCondition j u c) (r M n : ℕ) {g : σ.Q} (hg : g ≠ 0) (s s' : Set σ.arithmeticActionSubring)
    (h0 : ∀ O : ValuationSubring σ.Q, Over AlgebraicClosureCarrier O → ∃ β, O.valuation g * valueGroupInProof O a ≤ O.valuation (j β) ^ r * valueGroupInProof O b ^ n)
    (h1 : ∀ q ∉ s', ∃ β, (∀ k, (σ.valuationSubringInProof_7 q).valuation (u β k) = 1) ∧
      (σ.valuationSubringInProof_7 q).valuation g * valueGroupInProof (σ.valuationSubringInProof_7 q) a ≤ (σ.valuationSubringInProof_7 q).valuation (j β) ^ r * valueGroupInProof (σ.valuationSubringInProof_7 q) b ^ n)
    (h2 : ∀ q ∈ s, ∃ β, (σ.valuationSubringInProof_7 q).valuation g * valueGroupInProof (σ.valuationSubringInProof_7 q) a ≤
      (σ.valuationSubringInProof_7 q).valuation (j β) ^ r * (σ.valuationSubringInProof_7 q).valuation (σ.intermediateFieldRep q) ^ (r + M) * valueGroupInProof (σ.valuationSubringInProof_7 q) b ^ n) :
    σ.gam a + M * σ.matrixInProof_133 s ≤ n * σ.gam b + r * c + r * σ.matrixInProof_133 s' := by
  obtain ⟨τ, _, b', e1, -, e2⟩ := σ.affineHeightDistinct b n
  simp only [← e1, ← valuationIdentity_49 _ g, ← map_pow, ← map_mul] at h0 h1 h2
  rw [← σ.gamEqTor a hg]
  replace ha := smul_ne_zero hg ha
  generalize g • a = a at h0 h1 h2 ha
  obtain ⟨N, hN, ht⟩ := σ.transfer a b' _ h0
  obtain ⟨f, hf, hc⟩ := hc
  have rj := eventually_all.2 fun β => σ.repIdentity_10 (j β) r
  have m := σ.limsupENNRealBound ((ht.and (hf.and (rj.and ((σ.algebraMapNeZero_4 ha).and e2)))).mono fun i ⟨ht, hf, rj, ha, e2⟩ =>
    (eNNRealBound_6 (b := fun j => σ.rep (b' j) i) ha hf r M N hN (by simpa only [rj] using ht.1)
      (by simpa only [rj] using ht.2)).trans (add_le_add_left (ENNReal.ofReal_add_le.trans (add_le_add_left
        (ENNReal.ofReal_add_le.trans_eq (congrArg₂ (· + ·) ((congrArg _ e2).trans (ENNReal.ofReal_mul n.cast_nonneg))
          (ENNReal.ofReal_mul r.cast_nonneg))) _)) _))
  rw [limsupENNRealIdentity_3, limsupENNRealIdentity_3, limsupENNRealIdentity_3, limsupENNRealIdentity_3, σ.limsupENNRealIdentity_2 (natCast_ne_top _), σ.limsupENNRealIdentity_2 (natCast_ne_top _),
    σ.limsupENNRealIdentity_2 ofReal_ne_top, σ.limsupENNRealIdentity_2 ofReal_ne_top, σ.limsupENNRealEqZero ofReal_ne_top, add_zero, ← limsupENNRealIdentity, ← limsupENNRealIdentity, ← limsupENNRealIdentity,
    ofReal_natCast, ofReal_natCast] at m
  refine (add_le_add_right (mul_le_mul_right (σ.matrixLeLimsupENNReal _ fun q hq => ?_) _) _).trans (m.trans (add_le_add
    (add_le_add_right (mul_le_mul_right hc _) _) (mul_le_mul_right (σ.limsupENNRealLeMatrix _ fun q hq => by_contra fun e => ?_) _)))
  · obtain ⟨β, h⟩ := h2 q hq
    filter_upwards [(σ.valueGroupIff_2 q _ _ _).1 h, σ.repIdentity (j β ^ r) (σ.intermediateFieldRep q ^ (r + M)), rj, σ.repIdentity_10 (σ.intermediateFieldRep q) (r + M),
      σ.repIdentity_21 q] with i h e1 e2 e3Impl e4
    exact ⟨β, by rwa [e1, e2, e3Impl, e4] at h⟩
  · obtain ⟨β, hu, h⟩ := h1 q e
    obtain ⟨i, h, hq, e2, hu⟩ := (((σ.valueGroupIff_2 q _ _ _).1 h).and (hq.and (rj.and
      (eventually_all.2 fun k => (σ.valuationSubringIffRep q _).1.1 (hu k))))).exists
    exact hq ⟨β, hu, by rwa [e2] at h⟩
end
theorem valuationLeGam (a : ι → σ.Q) (i : ι) (M : ℕ) (h : a i ≠ 0) : M * σ.matrixInProof_133 {q | (σ.valuationSubringInProof_7 q).valuation (a i) ≤
    (σ.valuationSubringInProof_7 q).valuation (σ.intermediateFieldRep q) ^ M * valueGroupInProof (σ.valuationSubringInProof_7 q) a} ≤ σ.gam a := by
  have l : ∀ O : ValuationSubring σ.Q, O.valuation (a i) ≤ valueGroupInProof O a := fun O =>
    Finset.le_sup (f := fun i => O.valuation (a i)) (Finset.mem_univ i)
  have v : ∀ O : ValuationSubring σ.Q, valueGroupInProof O (fun _ : Unit => (1 : σ.Q)) = 1 := fun O => by simp [valueGroupInProof]
  simpa [gamEqZero] using σ.gamBound_2 (a := fun _ : Unit => 1) a (fun e => one_ne_zero (congrFun e ())) σ.monoENNRealGt 0 M 1 h
    _ ∅ (fun O _ => ⟨(), by simpa [v] using l O⟩) (fun q _ => ⟨(), by simpa [v] using l _⟩)
    fun q (hq : q ∈ {q | (σ.valuationSubringInProof_7 q).valuation (a i) ≤ (σ.valuationSubringInProof_7 q).valuation (σ.intermediateFieldRep q) ^ M * valueGroupInProof (σ.valuationSubringInProof_7 q) a}) =>
      ⟨(), by simpa [v] using hq⟩

structure NumberFieldFinrankCondition_4 : Type 1 where
  P : Type
  O : P → ValuationSubring σ.Q
  ϖ : P → σ.Q
  subfieldInProof_2 : P → IntermediateField AlgebraicClosureCarrier σ.Q
  mass : Set P → ℝ≥0∞
  elimBound_3 : ∀ q, Over AlgebraicClosureCarrier (O q)
  hValueNeZero_14 : ∀ q, ϖ q ≠ 0
  hValuationLtOne_2 : ∀ q, (O q).valuation (ϖ q) < 1
  discrete : ∀ q, ∀ a ∈ subfieldInProof_2 q, (O q).valuation a < 1 → (O q).valuation a ≤ (O q).valuation (ϖ q)
  mulEqMapMatrix : ∀ q (χ : Polynomial σ.Q) (a), χ.Monic → (∀ i, χ.coeff i ∈ subfieldInProof_2 q ∧ χ.coeff i ∈ O q) → χ.eval a = 0 →
    (O q).valuation (χ.derivative.eval a) = 1 → a ∈ subfieldInProof_2 q
  empty : mass ∅ = 0
  mono : ∀ s s', s ⊆ s' → mass s ≤ mass s'
  union : ∀ s s', mass (s ∪ s') ≤ mass s + mass s'
  hMassBound : ∀ a, mass {q | a ∉ subfieldInProof_2 q} ≤ σ.hasDerivAtEqEta a
  mulLeCard_6 : ∀ a D, σ.IntermediateFieldFiniteDimensional a D → σ.hasDerivAtEqEta a ≤ D * mass {q | a ∉ subfieldInProof_2 q}
  zero : ∀ (ι : Type) [Fintype ι] (a : ι → σ.Q) (i : ι) (M : ℕ), a i ≠ 0 →
    M * mass {q | (O q).valuation (a i) ≤ (O q).valuation (ϖ q) ^ M * valueGroupInProof (O q) a} ≤ σ.gam a
  evalInProof_2 : ∀ (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (x) (n : σ.I → ℕ) (D) (q), S.OverValuationCondition_2 x → S.IsPrimeTrdegCondition D → S.PushLamCondition D →
    ∃ P ∈ D, (O q).valuation (aeval (σ.fixedFieldMemIcc S x n) P) = 1
  prim : ∀ (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (x) (n : σ.I → ℕ) (q), S.OverValuationCondition_2 x → valueGroupInProof (O q) (σ.fixedFieldMemIcc S x n) = 1

def finiteDimensionalNeIsIntegral : σ.NumberFieldFinrankCondition_4 where
  P := σ.arithmeticActionSubring
  O := σ.valuationSubringInProof_7
  ϖ := σ.intermediateFieldRep
  subfieldInProof_2 := σ.intermediateFieldInProof_119
  mass := σ.matrixInProof_133
  elimBound_3 := σ.overValuationSubring
  hValueNeZero_14 q := (σ.valuationSubringBound_3 q).1
  hValuationLtOne_2 q := (σ.valuationSubringBound_3 q).2.1
  discrete q := (σ.valuationSubringBound_3 q).2.2
  mulEqMapMatrix := σ.aMemIntermediateField_5
  empty := σ.matrixEqZero_67
  mono := σ.matrixBound_72
  union := σ.matrixBound_71
  hMassBound a := (σ.matrixIdentity_1123 a).le
  mulLeCard_6 a D h := by rw [σ.matrixIdentity_1123 a]; exact le_mul_of_one_le_left' (by exact_mod_cast h.aIdentity)
  zero _ _ a i M h := σ.valuationLeGam a i M h
  evalInProof_2 := σ.valuationSubringEqOne_4
  prim := σ.valueGroupEqOne_2

theorem matrixLeCard_8 (s : ι → Set σ.arithmeticActionSubring) (c : ℝ≥0∞) (h : ∀ i, σ.matrixInProof_133 (s i) ≤ c) : σ.matrixInProof_133 (⋃ i, s i) ≤ Fintype.card ι * c := by
  classical
  have : ∀ t : Finset ι, σ.matrixInProof_133 (⋃ i ∈ t, s i) ≤ t.card * c := fun t => by
    induction t using Finset.induction_on with
    | empty => simp [matrixEqZero_67]
    | insert i t hi ih =>
      rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hi, Nat.cast_succ, add_mul, one_mul, add_comm]
      exact (σ.matrixBound_71 _ _).trans (add_le_add (h i) ih)
  simpa using this Finset.univ
theorem matrixEqZero_75 (s : ι → σ.Q) (h : ∀ i, σ.MatrixDerivationCondition (s i)) : σ.matrixInProof_133 {q | ∃ i, s i ∉ σ.intermediateFieldInProof_119 q} = 0 := by
  rw [Set.setOf_exists]
  simpa using σ.matrixLeCard_8 _ 0 fun i => ((σ.matrixIdentity_1123 (s i)).trans (h i).2.1).le
theorem matrixLeCard_7 (s : ι → σ.Q) (h : ∀ a ∈ totalDegreeEqAeval s, σ.MatrixDerivationCondition a) (h0 : ∀ i, s i ≠ 0) :
    σ.matrixInProof_133 {q | ∃ i, (σ.valuationSubringInProof_7 q).valuation (s i) ≠ valueGroupInProof (σ.valuationSubringInProof_7 q) s} ≤ Fintype.card ι * σ.gam s := by
  rw [Set.setOf_exists]
  refine σ.matrixLeCard_8 _ _ fun i => ?_
  have h1 := σ.valuationLeGam s i 1 (h0 i)
  rw [Nat.cast_one, one_mul, ← add_zero (σ.matrixInProof_133 _), ← σ.matrixEqZero_75 (fun j => s i / s j) fun j => h _ ⟨i, j, rfl⟩] at h1
  refine (σ.matrixBound_72 _ _ fun q hq => or_iff_not_imp_right.2 fun e => ?_).trans ((σ.matrixBound_71 _ _).trans h1)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩ fun i => (σ.valuationSubringInProof_7 q).valuation (s i)
  have p := zero_lt_iff.2 ((map_ne_zero (σ.valuationSubringInProof_7 q).valuation).2 (h0 j))
  have := (σ.valuationSubringBound_3 q).2.2 (s i / s j) (not_not.1 fun e' => e ⟨j, e'⟩) (by
    rw [map_div₀, div_lt_one₀ p, ← hj]
    exact lt_of_le_of_ne (Finset.le_sup (f := fun i => (σ.valuationSubringInProof_7 q).valuation (s i)) (Finset.mem_univ i)) hq)
  rwa [map_div₀, div_le_iff₀ p, ← hj, ← pow_one ((σ.valuationSubringInProof_7 q).valuation (σ.intermediateFieldRep q))] at this
theorem matrixEqZero_115 (s : ι → σ.Q) (h : ∀ i, σ.MatrixDerivationCondition (s i)) : σ.matrixInProof_133 {q | ∃ i, s i ∉ σ.intermediateFieldInProof_119 q} = 0 := σ.matrixEqZero_75 s h
end UltrafilterTendstoAtTopRepData

end
end ValuationHeightToolkit
