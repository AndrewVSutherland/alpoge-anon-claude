module
public import P.EffectiveFunctionFields.PlaceDeterminants.BoundConditionCondition
public import P.EffectiveVojtaInequality.IteratedDerivatives.MvPolynomialIdentity
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveFunctionFields.PlaceDeterminants.Arithmetic

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.PlaceDeterminants
open AbcStatement Module Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition
open Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory
open Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants (surjectiveIffValuation)
open Fintype (card)

private theorem boundedDegree {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : Bounded g P)
    (hg : g ≤ g') : Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : AlgOfSize g y x) (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, boundedDegree hb hg, he⟩

private theorem algOfSize_2 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize g y 0 := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]
    exact hg
  · rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X_same]
    simpa using Nat.one_le_two_pow

private theorem algOfSize_5 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize g y 1 := by
  classical
  have hNeInProof : (Finsupp.single (none : Option τ) 1) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  set P : MvPolynomial (Option τ) ℤ := MvPolynomial.X none - 1 with hP
  have hc : ∀ a, P.coeff a = (if Finsupp.single none 1 = a then 1 else 0) - if 0 = a then 1 else 0 :=
    fun a => by rw [hP, MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_one]
  refine ⟨P, fun h => ?_, ⟨?_, ?_⟩, by simp [hP]⟩
  · have h0 := hc 0
    rw [h, if_neg hNeInProof, if_pos rfl] at h0
    simp at h0
  · refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_one]
    simpa using hg
  · calc ∑ a ∈ P.support, (P.coeff a).natAbs ≤ ∑ a ∈ {Finsupp.single none 1, 0}, (P.coeff a).natAbs := by
          refine Finset.sum_le_sum_of_subset fun a ha => ?_
          rw [MvPolynomial.mem_support_iff, hc] at ha
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_contra h
          push_neg at h
          rw [if_neg (Ne.symm h.1), if_neg (Ne.symm h.2)] at ha
          exact ha (sub_self 0)
      _ = 2 := by
          rw [Finset.sum_pair hNeInProof, hc, hc, if_pos rfl, if_neg hNeInProof.symm, if_neg hNeInProof, if_pos rfl]
          norm_num
      _ ≤ 2 ^ g := by simpa using Nat.pow_le_pow_right two_pos hg

private theorem algOfSize_31 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) (p : Prop)
    [Decidable p] : AlgOfSize g y (if p then 1 else 0) := by
  split_ifs
  exacts [algOfSize_5 y hg, algOfSize_2 y hg]

private theorem gBound_12 {X : EtaleCoordinates} {g : ℕ} (h : X.CardNatAbsCondition g) : X.s ≤ g :=
  le_trans (Nat.le_add_left _ _) h.card_le

private theorem oneLeG {X : EtaleCoordinates} {g : ℕ} (h : X.CardNatAbsCondition g) (i : Fin X.s) : 1 ≤ g :=
  (Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne').trans (gBound_12 h)

private theorem eMemSubmodule (expansion : CharZeroIntermediateFieldCondition_6) (X : EtaleCoordinates) {E : Derivation ℚ X.K X.K}
    (hE : ∀ x ∈ X.κ, E x = 0) : E ∈ Submodule.span X.K (Set.range X.D) := by
  rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i x hx => X.vertical i x hx, X.dual⟩ E hE]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

private theorem linearIndependentDual (X : EtaleCoordinates) : LinearIndependent X.K X.D := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h := congrArg (fun E : Derivation ℚ X.K X.K => E (X.T i)) hc
  simpa [sumIdentity_200, X.dual] using h

private theorem unfoldEtaleCoordinates (X : EtaleCoordinates) {g : ℕ} (hX : X.CardNatAbsCondition g) : X.LinearIndependentCondition g X.D :=
  ⟨X.vertical, linearIndependentDual X, fun a i => by
    rw [X.dual]
    exact algOfSize_31 _ (oneLeG hX i) _⟩

private theorem algebraicIndependentLeCard (expansion : CharZeroIntermediateFieldCondition_6) (X : EtaleCoordinates) {r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (hValueEqZero_54 : ∀ a, ∀ x ∈ X.κ, v a x = 0) (hvImpl : LinearIndependent X.K v) :
    ∃ (μ : Type) (_ : Fintype μ) (ι : μ → Fin X.s), LinearIndependent X.K (Sum.elim v (X.D ∘ ι)) ∧
      Submodule.span X.K (Set.range (Sum.elim v (X.D ∘ ι))) = Submodule.span X.K (Set.range X.D) := by
  classical
  have hs : LinearIndepOn X.K id (Set.range v) := hvImpl.linearIndepOn_id
  have hst : Set.range v ⊆ Set.range v ∪ Set.range X.D := Set.subset_union_left
  have hbt := hs.extend_subset hst
  have hvb := hs.subset_extend hst
  have htbImpl := hs.subset_span_extend hst
  have hElimIdentity_4 := hs.linearIndepOn_extend hst
  set b := hs.extend hst
  have hfin : (b \ Set.range v).Finite :=
    ((Set.finite_range v).union (Set.finite_range X.D)).subset (Set.sdiff_subset.trans hbt)
  have hRangeEqBy : Set.range v ∪ Set.range X.D ⊆ Submodule.span X.K (Set.range X.D) := by
    rintro _ (⟨a, rfl⟩ | ⟨l, rfl⟩)
    · exact eMemSubmodule expansion X (hValueEqZero_54 a)
    · exact Submodule.subset_span ⟨l, rfl⟩
  let d : ↥(b \ Set.range v) → Derivation ℚ X.K X.K := fun x => x.1
  have hDBound : ∀ x : ↥(b \ Set.range v), ∃ l, X.D l = x.1 := fun x => by
    rcases hbt x.2.1 with h | h
    · exact absurd h x.2.2
    · exact h
  choose ι hι using hDBound
  have hdeq : X.D ∘ ι = d := funext hι
  have hrange : b ⊆ Set.range (Sum.elim v d) := by
    intro y hy
    by_cases h : y ∈ Set.range v
    · obtain ⟨a, rfl⟩ := h
      exact ⟨.inl a, rfl⟩
    · exact ⟨.inr ⟨y, hy, h⟩, rfl⟩
  have hsub : Set.range (Sum.elim v d) ⊆ b := by
    rintro _ ⟨k | x, rfl⟩
    · exact hvb ⟨k, rfl⟩
    · exact x.2.1
  have hinj : Function.Injective (Sum.elim v d) := by
    rintro (a | x) (a' | x') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg _ (hvImpl.injective h)
    · exact absurd ⟨a, h⟩ x'.2.2
    · exact absurd ⟨a', h.symm⟩ x.2.2
    · exact congrArg _ (Subtype.ext h)
  have hli : LinearIndependent X.K (Sum.elim v d) :=
    hElimIdentity_4.comp (fun k => (⟨Sum.elim v d k, hsub ⟨k, rfl⟩⟩ : b)) fun k k' h => hinj (congrArg Subtype.val h)
  have hmem : ∀ k, Sum.elim v d k ∈ Submodule.span X.K (Set.range X.D) := fun k => hRangeEqBy (hbt (hsub ⟨k, rfl⟩))
  refine ⟨↥(b \ Set.range v), hfin.fintype, ι, ?_, ?_⟩ <;> rw [hdeq]
  · exact hli
  · refine le_antisymm ?_ ?_
    · exact Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hmem k)
    · rw [Submodule.span_le]
      intro y hy
      exact Submodule.span_mono hrange (htbImpl (Or.inr hy))

private theorem gEqZero_11 (expansion : CharZeroIntermediateFieldCondition_6) (X : EtaleCoordinates) {K' : Type} [Field K']
    (j : X.K →+* K') {κ : Type} [Fintype κ] [DecidableEq κ] (u : κ → Derivation ℚ X.K X.K)
    (hu : LinearIndependent X.K u) (hκ : ∀ k, ∀ x ∈ X.κ, u k x = 0)
    (hspanImpl : Submodule.span X.K (Set.range u) = Submodule.span X.K (Set.range X.D)) (g : κ → K')
    (hg : ∀ x, ∑ k, g k * j (u k x) = 0) : g = 0 := by
  have hD : ∀ l, ∃ c : κ → X.K, ∑ k, c k • u k = X.D l := fun l => by
    rw [← Submodule.mem_span_range_iff_exists_fun, hspanImpl]
    exact Submodule.subset_span ⟨l, rfl⟩
  choose F hF using hD
  have hexpImpl : ∀ k, u k = ∑ m, u k (X.T m) • X.D m := fun k =>
    expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i x hx => X.vertical i x hx, X.dual⟩ (u k) (hκ k)
  have key : ∀ k i, ∑ m, u k (X.T m) * F m i = if k = i then 1 else 0 := by
    intro k
    have h2 : ∑ i, (∑ m, u k (X.T m) * F m i) • u i = u k := by
      conv_rhs => rw [hexpImpl k]
      simp only [← hF, Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    have h1 : ∑ i, ((∑ m, u k (X.T m) * F m i) - if k = i then 1 else 0) • u i = 0 := by
      simp [sub_smul, Finset.sum_sub_distrib, h2, ite_smul]
    intro i
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hu _ h1 i)
  funext k
  calc g k = ∑ i, g i * j (∑ m, u i (X.T m) * F m k) := by simp [key, apply_ite j]
    _ = ∑ m, (∑ i, g i * j (u i (X.T m))) * j (F m k) := by
        simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = 0 := by simp [hg]

variable {X X' : EtaleCoordinates} (ε : EtaleCoordinates.EtaleCoordinatesCoordConstPrimesData X X')

private theorem sumIdentity_552 (ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3) (E : Derivation ℚ X'.K X'.K)
    (hE : ∀ x ∈ X'.κ, E x = 0) (x : X.K) : E (ε.j x) = ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l x) := by
  let _ : Algebra X.K X'.K := ε.j.toAlgebra
  let f : X.K →ₗ[ℚ] X'.K := E.toLinearMap.comp ε.j.toRatAlgHom.toLinearMap -
    ∑ l, E (X'.T (ε.e l)) • ε.j.toRatAlgHom.toLinearMap.comp (X.D l).toLinearMap
  have hf : ∀ y, f y = E (ε.j y) - ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l y) := fun y => by simp [f]
  let F : Derivation ℚ X.K X'.K := Derivation.mk' f fun a b => by
    rw [Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra, hf, hf, hf, map_mul,
      Derivation.leibniz]
    have hs : ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l (a * b)) =
        ε.j a * ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l b) + ε.j b * ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l a) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      ring
    rw [hs, smul_eq_mul, smul_eq_mul]
    ring
  have hF0 : ∀ y, F y = f y := fun y => rfl
  have hF : F = 0 := ext X.K X.κ X'.K (Fin X.s) X.T X.basis F (fun y hy => ?_) (fun i => ?_)
  · have h0 := congrArg (fun G : Derivation ℚ X.K X'.K => G x) hF
    simp only [hF0, hf, Derivation.zero_apply, sub_eq_zero] at h0
    exact h0
  · rw [hF0, hf, hE _ (ε.const y hy)]
    simp [X.vertical _ y hy]
  · rw [hF0, hf, ← ε.coord]
    simp [X.dual, apply_ite, Finset.sum_ite_eq']

private theorem sumIdentityVerticalEq (ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3) (l : Fin X.s) (y : X.K) :
    X'.D (ε.e l) (ε.j y) = ε.j (X.D l y) := by
  rw [sumIdentity_552 ε ext _ (X'.vertical _) y]
  simp [X'.dual]

private theorem valueEqZero_1026 (ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3) {i : Fin X'.s} (hi : ∀ l, ε.e l ≠ i) (y : X.K) :
    X'.D i (ε.j y) = 0 := by
  rw [sumIdentity_552 ε ext _ (X'.vertical _) y]
  exact Finset.sum_eq_zero fun m _ => by rw [X'.dual, if_neg (Ne.symm (hi m)), zero_mul]

private def lift (u : Derivation ℚ X.K X.K) : Derivation ℚ X'.K X'.K :=
  ∑ l, ε.j (u (X.T l)) • X'.D (ε.e l)

private theorem liftEqFinsupp (u : Derivation ℚ X.K X.K) (x : X'.K) :
    lift ε u x = ∑ l, ε.j (u (X.T l)) * X'.D (ε.e l) x := by
  simp only [lift, sumIdentity_200, Derivation.smul_apply, smul_eq_mul]

private theorem liftEqZero_3 (u : Derivation ℚ X.K X.K) : ∀ x ∈ X'.κ, lift ε u x = 0 := fun x hx => by
  rw [liftEqFinsupp]
  simp [X'.vertical _ x hx]

private theorem liftIdentity (expansion : CharZeroIntermediateFieldCondition_6) (ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3) {u : Derivation ℚ X.K X.K}
    (hu : ∀ x ∈ X.κ, u x = 0) (y : X.K) : lift ε u (ε.j y) = ε.j (u y) := by
  rw [liftEqFinsupp]
  simp_rw [sumIdentityVerticalEq ε ext]
  conv_rhs => rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i z hz => X.vertical i z hz, X.dual⟩ u hu]
  simp [map_sum]

private theorem liftEqAlgebraMap (u : Derivation ℚ X.K X.K) (l : Fin X.s) :
    lift ε u (X'.T (ε.e l)) = ε.j (u (X.T l)) := by
  rw [liftEqFinsupp]
  simp [X'.dual]

private theorem liftEqZero_4 (u : Derivation ℚ X.K X.K) {i : Fin X'.s} (hi : ∀ l, ε.e l ≠ i) :
    lift ε u (X'.T i) = 0 := by
  rw [liftEqFinsupp]
  exact Finset.sum_eq_zero fun m _ => by rw [X'.dual, if_neg (hi m), mul_zero]

private theorem eMemSubmodule_3 (expansion : CharZeroIntermediateFieldCondition_6) {E : Derivation ℚ X'.K X'.K}
    (hE : ∀ x ∈ X'.κ, E x = 0) (h0 : ∀ m, E (X'.T (ε.e m)) = 0) :
    E ∈ Submodule.span X'.K (Set.range fun i : {i : Fin X'.s // ∀ l, ε.e l ≠ i} => X'.D i.1) := by
  rw [expansion X'.K X'.κ X'.s X'.T X'.D X'.basis ⟨fun i x hx => X'.vertical i x hx, X'.dual⟩ E hE]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : ∃ l, ε.e l = i
  · obtain ⟨l, rfl⟩ := hi
    rw [h0, zero_smul]
    exact Submodule.zero_mem _
  · push_neg at hi
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)

private theorem oneIdentity_62 (w : Option Nat.Primes) : elimPadicNorm w 1 = 1 := by
  cases w <;> simp [elimPadicNorm]

private theorem valueNonneg_18 (x : ℚ) : 0 ≤ ht x := by
  unfold AbcStatement.ht
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Height.zero_le_logHeight₁ x

private theorem sizeDim {Y : EtaleCoordinates} {g e e' : ℕ} {J : ℝ} (h : Y.IntermediateFieldValMaskMaskData g e J) (he : e' ≤ e) :
    Y.IntermediateFieldValMaskMaskData g e' J := by
  obtain ⟨hs, hT, ⟨hJImpl, hc⟩, hgen⟩ := h
  refine ⟨hs, hT, ⟨le_trans (by exact_mod_cast he) hJImpl, fun k => le_trans ?_ (hc k)⟩,
    fun f hf => hgen f (algOfSize hf he)⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) (valueNonneg_18 _)

private abbrev ArithmeticCarrier_10 : Type := {i : Fin X'.s // ∀ l, ε.e l ≠ i}

private def derivationInProof_25 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) :
    Fin r ⊕ ArithmeticCarrier_10 ε → Derivation ℚ X'.K X'.K :=
  Sum.elim (fun a => lift ε (v a)) fun i => X'.D i.1

private def derivationInProof_99 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) {μ : Type} (ι : μ → Fin X.s) :
    (Fin r ⊕ ArithmeticCarrier_10 ε) ⊕ μ → Derivation ℚ X'.K X'.K :=
  Sum.elim (derivationInProof_25 ε v) fun b => X'.D (ε.e (ι b))

omit ε in
theorem liftCondition_185 : LiftCondition_54 := by
  intro expansion ext liftCondition_22 G G' hGG' bGt foldrInProof_3 liftCondition_4 quotient X X' ε E Φ Φ' r r' g g' v v' J hgg' hClosedBallMembership
    hAbsNonnegIdentity_2 hΦ latticeInProof_18 hGood hvImpl hv' hP
  classical
  have hG : ValuationCondition G := hGG'.1
  have hDetEqBy : ∀ b, G b ≤ G' b := fun b => hGG'.le (i := 1) (by rw [Function.iterate_one]) (by norm_num)
  have hX : X.IntermediateFieldValMaskMaskData g (G g) J := sizeDim hClosedBallMembership (hDetEqBy g)
  have hX' : X'.IntermediateFieldValMaskMaskData g' (G g') J := sizeDim hAbsNonnegIdentity_2 (hDetEqBy g')
  obtain ⟨μ, _, ι, hli, hspanImpl⟩ := algebraicIndependentLeCard expansion X hvImpl.1 hvImpl.2.1
  have hElimIdentity_26 : ∀ k, ∀ x ∈ X.κ, Sum.elim v (X.D ∘ ι) k x = 0 := by
    rintro (a | b)
    exacts [hvImpl.1 a, X.vertical _]
  have hElimIdentity_29 : X.LinearIndependentCondition g (Sum.elim v (X.D ∘ ι)) := ⟨hElimIdentity_26, hli, by
    rintro (a | b) i
    · exact hvImpl.2.2 a i
    · show AlgOfSize g X.y (X.D (ι b) (X.T i))
      rw [X.dual]
      exact algOfSize_31 _ (oneLeG hX.1 i) _⟩
  have hlm : ∀ a y, lift ε (v a) (ε.j y) = ε.j (v a y) := fun a y => liftIdentity ε expansion ext (hvImpl.1 a) y
  have f1 : ∀ a y, derivationInProof_99 ε v ι (.inl (.inl a)) (ε.j y) = ε.j (v a y) := hlm
  have f2 : ∀ (i : ArithmeticCarrier_10 ε) y, derivationInProof_99 ε v ι (.inl (.inr i)) (ε.j y) = 0 := fun i y =>
    valueEqZero_1026 ε ext i.2 y
  have f3Impl : ∀ b y, derivationInProof_99 ε v ι (.inr b) (ε.j y) = ε.j (X.D (ι b) y) := fun b y =>
    sumIdentityVerticalEq ε ext (ι b) y
  have hDerivationIdentity_18 : ∀ k, ∀ x ∈ X'.κ, derivationInProof_99 ε v ι k x = 0 := by
    rintro ((a | i) | b)
    exacts [liftEqZero_3 ε _, X'.vertical _, X'.vertical _]
  have hLinearIndependentEqBy_27 : LinearIndependent X'.K (derivationInProof_99 ε v ι) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hnew : ∀ i : ArithmeticCarrier_10 ε, c (.inl (.inr i)) = 0 := by
      intro i
      have e1 : ∀ a, derivationInProof_99 ε v ι (.inl (.inl a)) (X'.T i.1) = 0 := fun a => liftEqZero_4 ε (v a) i.2
      have e2 : ∀ k : ArithmeticCarrier_10 ε, derivationInProof_99 ε v ι (.inl (.inr k)) (X'.T i.1) = if k = i then 1 else 0 :=
        fun k => by
          show X'.D k.1 (X'.T i.1) = _
          rw [X'.dual]
          simp [Subtype.ext_iff]
      have e3Impl : ∀ b, derivationInProof_99 ε v ι (.inr b) (X'.T i.1) = 0 := fun b => by
        show X'.D (ε.e (ι b)) (X'.T i.1) = 0
        rw [X'.dual, if_neg (i.2 (ι b))]
      have h := congrArg (fun F : Derivation ℚ X'.K X'.K => F (X'.T i.1)) hc
      simpa [sumIdentity_200, Fintype.sum_sum_type, e1, e2, e3Impl] using h
    have hrestImpl : (Sum.elim (fun a => c (.inl (.inl a))) fun b => c (.inr b) : Fin r ⊕ μ → X'.K) = 0 := by
      refine gEqZero_11 expansion X ε.j _ hli hElimIdentity_26 hspanImpl _ fun y => ?_
      have h := congrArg (fun F : Derivation ℚ X'.K X'.K => F (ε.j y)) hc
      simp only [Fintype.sum_sum_type, Derivation.add_apply, sumIdentity_200, Derivation.smul_apply,
        smul_eq_mul, Derivation.zero_apply] at h
      have k1Impl : ∑ a, c (.inl (.inl a)) * derivationInProof_99 ε v ι (.inl (.inl a)) (ε.j y) =
          ∑ a, c (.inl (.inl a)) * ε.j (v a y) := Finset.sum_congr rfl fun a _ => by rw [f1]
      have k2Impl : ∑ i, c (.inl (.inr i)) * derivationInProof_99 ε v ι (.inl (.inr i)) (ε.j y) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [f2, mul_zero]
      have k3 : ∑ b, c (.inr b) * derivationInProof_99 ε v ι (.inr b) (ε.j y) =
          ∑ b, c (.inr b) * ε.j (X.D (ι b) y) := Finset.sum_congr rfl fun b _ => by rw [f3Impl]
      rw [k1Impl, k2Impl, k3, add_zero] at h
      rw [Fintype.sum_sum_type]
      simpa using h
    rintro ((a | i) | b)
    · exact congrFun hrestImpl (.inl a)
    · exact hnew i
    · exact congrFun hrestImpl (.inr b)
  have hAlgOfSizeEqBy_26 : ∀ k i, AlgOfSize g' X'.y (derivationInProof_99 ε v ι k (X'.T i)) := by
    rintro ((a | k) | b) i
    · show AlgOfSize g' X'.y (lift ε (v a) (X'.T i))
      by_cases hi : ∃ l, ε.e l = i
      · obtain ⟨l, rfl⟩ := hi
        rw [liftEqAlgebraMap]
        exact algOfSize (ε.size g _ (hvImpl.2.2 a l)) hgg'
      · push_neg at hi
        rw [liftEqZero_4 ε _ hi]
        exact algOfSize_2 _ (oneLeG hX'.1 i)
    · show AlgOfSize g' X'.y (X'.D k.1 (X'.T i))
      rw [X'.dual]
      exact algOfSize_31 _ (oneLeG hX'.1 i) _
    · show AlgOfSize g' X'.y (X'.D (ε.e (ι b)) (X'.T i))
      rw [X'.dual]
      exact algOfSize_31 _ (oneLeG hX'.1 i) _
  have hDerivationIdentity_17 : X'.LinearIndependentCondition g' (derivationInProof_99 ε v ι) := ⟨hDerivationIdentity_18, hLinearIndependentEqBy_27, hAlgOfSizeEqBy_26⟩
  have hDerivationIdentity_11 : X'.LinearIndependentCondition g' (derivationInProof_25 ε v) :=
    ⟨fun k => hDerivationIdentity_18 (.inl k), hLinearIndependentEqBy_27.comp Sum.inl Sum.inl_injective, fun k => hAlgOfSizeEqBy_26 (.inl k)⟩
  have hS2 : Submodule.span X'.K (Set.range v') = Submodule.span X'.K (Set.range (derivationInProof_25 ε v)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨a', rfl⟩
      obtain ⟨-, c, hc⟩ := (hP (v' a')).1 (Submodule.subset_span ⟨a', rfl⟩)
      have hE : v' a' - ∑ a, c a • lift ε (v a) ∈
          Submodule.span X'.K (Set.range fun i : ArithmeticCarrier_10 ε => X'.D i.1) := by
        refine eMemSubmodule_3 ε expansion (fun x hx => ?_) fun m => ?_
        · have hk : ∀ a, lift ε (v a) x = 0 := fun a => liftEqZero_3 ε (v a) x hx
          simp [sumIdentity_200, hv'.1 a' x hx, hk]
        · rw [ε.coord, Derivation.sub_apply, sumIdentity_200, hc]
          simp [hlm]
      have hsub : Submodule.span X'.K (Set.range fun i : ArithmeticCarrier_10 ε => X'.D i.1) ≤
          Submodule.span X'.K (Set.range (derivationInProof_25 ε v)) :=
        Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨.inr i, rfl⟩)
      have h2 : ∑ a, c a • lift ε (v a) ∈ Submodule.span X'.K (Set.range (derivationInProof_25 ε v)) :=
        Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl a, rfl⟩)
      simpa using Submodule.add_mem _ (hsub hE) h2
    · rintro _ ⟨a | i, rfl⟩
      · refine (hP _).2 ⟨liftEqZero_3 ε _, fun b => if b = a then 1 else 0, fun x => ?_⟩
        show lift ε (v a) (ε.j x) = _
        rw [hlm]
        simp
      · refine (hP _).2 ⟨X'.vertical _, 0, fun x => ?_⟩
        show X'.D i.1 (ε.j x) = _
        rw [valueEqZero_1026 ε ext i.2]
        simp
  have frameInProof_2 : Submodule.span X'.K (Set.range (derivationInProof_99 ε v ι)) = Submodule.span X'.K (Set.range X'.D) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨k, rfl⟩
      exact eMemSubmodule expansion X' (hDerivationIdentity_18 k)
    · rintro _ ⟨i, rfl⟩
      by_cases hi : ∃ l, ε.e l = i
      · obtain ⟨l, rfl⟩ := hi
        have hDl : X.D l ∈ Submodule.span X.K (Set.range (Sum.elim v (X.D ∘ ι))) := by
          rw [hspanImpl]
          exact Submodule.subset_span ⟨l, rfl⟩
        obtain ⟨F, hF⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).1 hDl
        let up : Fin r ⊕ μ → Derivation ℚ X'.K X'.K :=
          Sum.elim (fun a => derivationInProof_99 ε v ι (.inl (.inl a))) fun b => derivationInProof_99 ε v ι (.inr b)
        have hupImpl : ∀ k y, up k (ε.j y) = ε.j (Sum.elim v (X.D ∘ ι) k y) := by
          rintro (a | b) y
          exacts [f1 a y, f3Impl b y]
        have hExpansion : ∀ k, ∀ x ∈ X'.κ, up k x = 0 := by
          rintro (a | b)
          exacts [hDerivationIdentity_18 (.inl (.inl a)), hDerivationIdentity_18 (.inr b)]
        have hSubmoduleEqBy_56 : ∀ k, up k ∈ Submodule.span X'.K (Set.range (derivationInProof_99 ε v ι)) := by
          rintro (a | b)
          exacts [Submodule.subset_span ⟨.inl (.inl a), rfl⟩, Submodule.subset_span ⟨.inr b, rfl⟩]
        have hE : X'.D (ε.e l) - ∑ k, ε.j (F k) • up k ∈
            Submodule.span X'.K (Set.range fun i : ArithmeticCarrier_10 ε => X'.D i.1) := by
          refine eMemSubmodule_3 ε expansion (fun x hx => ?_) fun m => ?_
          · have hk : ∀ k, up k x = 0 := fun k => hExpansion k x hx
            simp [X'.vertical _ x hx, hk]
          · rw [ε.coord, Derivation.sub_apply, sumIdentityVerticalEq ε ext, sumIdentity_200, ← hF,
              sumIdentity_200]
            simp [hupImpl, map_sum]
        have hsub : Submodule.span X'.K (Set.range fun i : ArithmeticCarrier_10 ε => X'.D i.1) ≤
            Submodule.span X'.K (Set.range (derivationInProof_99 ε v ι)) :=
          Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨.inl (.inr i), rfl⟩)
        have h2 : ∑ k, ε.j (F k) • up k ∈ Submodule.span X'.K (Set.range (derivationInProof_99 ε v ι)) :=
          Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hSubmoduleEqBy_56 k)
        simpa using Submodule.add_mem _ (hsub hE) h2
      · push_neg at hi
        exact Submodule.subset_span ⟨.inl (.inr ⟨i, hi⟩), rfl⟩
  obtain ⟨hRangeIdentity_64, hExpansionSizes, -, hArithmeticIdentity_5⟩ := liftCondition_4 X E Φ g (Fin r ⊕ μ) (Sum.elim v (X.D ∘ ι)) J hX hΦ hElimIdentity_29
  obtain ⟨hSwapEqBy, hFinitePlace_2, -, -⟩ := liftCondition_4 X E Φ g (Fin r) v J hX hΦ hvImpl
  obtain ⟨hRangeIdentity_62, hLogIdentity_83, -, hLiftConditionDerivation_2⟩ := liftCondition_4 X' E Φ' g' _ (derivationInProof_25 ε v) J hX' latticeInProof_18 hDerivationIdentity_11
  obtain ⟨hLiftConditionDerivation, hLevelBound_2, -, hMatrix_9⟩ := liftCondition_4 X' E Φ' g' _ (derivationInProof_99 ε v ι) J hX' latticeInProof_18 hDerivationIdentity_17
  have hVolumeIdentity_3 : X.integralIdentity E Φ X.D = X.integralIdentity E Φ (Sum.elim v (X.D ∘ ι)) :=
    hArithmeticIdentity_5 (Fin X.s) X.D (unfoldEtaleCoordinates X hX.1) hspanImpl.symm
  have hIntegralIdentityIdentity_11 : X'.integralIdentity E Φ' v' = X'.integralIdentity E Φ' (derivationInProof_25 ε v) := hLiftConditionDerivation_2 (Fin r') v' hv' hS2
  have hIntegralIdentityIdentity_7 : X'.integralIdentity E Φ' X'.D = X'.integralIdentity E Φ' (derivationInProof_99 ε v ι) :=
    hMatrix_9 (Fin X'.s) X'.D (unfoldEtaleCoordinates X' hX'.1) frameInProof_2.symm
  have hmem : ∀ x ∈ Φ, x ∈ X.z.A ∧ X.z.val x ≠ 0 ∧ ∀ k, Sum.elim v (X.D ∘ ι) k x / x ∈ X.z.A := by
    intro x hx
    have hxs : AlgOfSize g X.y x := hΦ.1.2 x hx
    have hxA : x ∈ X.z.A := hX.2.2.2 x (algOfSize hxs (hG.valuationStrictBound_2 g).le)
    let B : FieldCharZeroCharZeroQuotData := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hX.1.indep }
    have hinv : AlgOfSize (G g) X.y x⁻¹ := (bGt.1 B g x x hxs hxs).2.2.2.1
    have hMulEqMatrix : x⁻¹ ∈ X.z.A := hX.2.2.2 _ hinv
    have hx0 : x ≠ 0 := hΦ.2.1 x hx
    have hvalImpl : X.z.val x ≠ 0 := by
      intro h0
      have h1 := algebraMapInProof_2 X.z hxA hMulEqMatrix
      rw [mul_inv_cancel₀ hx0, valuationEqOne, h0, zero_mul] at h1
      exact one_ne_zero h1
    refine ⟨hxA, hvalImpl, fun k => ?_⟩
    have hk : Sum.elim v (X.D ∘ ι) k x ∈ X.z.A := hX.2.2.2 _ ((foldrInProof_3 X g _ _ hX.1 hElimIdentity_29).2.1 k x hxs)
    exact (mvPolynomialIdentity_17 X.z X.isLocal hk hxA hvalImpl).1
  set submoduleInProof_35 := card ↥Φ + card ↥Φ' + card (Fin r) + card (Fin r ⊕ ArithmeticCarrier_10 ε) + card μ with hNBound_4
  have hloc : ∀ w, X.matrixDet_6 E Φ (Sum.elim v (X.D ∘ ι)) w * X'.matrixDet_6 E Φ' (derivationInProof_25 ε v) w ≤
      evalNeTop (surjectiveIffValuation w) (G submoduleInProof_35) * (X'.matrixDet_6 E Φ' (derivationInProof_99 ε v ι) w * X.matrixDet_6 E Φ v w) := by
    intro w
    let A : ↥Φ → (Fin r ⊕ μ) → ℚ :=
      fun f => if X.CharZeroCondition_4 E w f then X.row (Sum.elim v (X.D ∘ ι)) f else 0
    let A' : ↥Φ' → (Fin r ⊕ ArithmeticCarrier_10 ε) ⊕ μ → ℚ :=
      fun f => if X'.CharZeroCondition_4 E w f then X'.row (derivationInProof_99 ε v ι) f else 0
    let m : Fin r → Fin r ⊕ ArithmeticCarrier_10 ε → ℚ := fun a => Sum.elim (fun b => if a = b then 1 else 0) fun _ => 0
    have hallImpl : ∀ f : ↥Φ, X'.CharZeroCondition_4 E w (ε.j f) ↔ X.CharZeroCondition_4 E w f := fun f => by
      unfold EtaleCoordinates.CharZeroCondition_4
      rw [(ε.val f.1 (hmem f.1 f.2).1).2]
    have mulLeAdd : ∀ (f : ↥Φ) k, X'.z.val (ε.j (Sum.elim v (X.D ∘ ι) k f.1 / f.1)) =
        X.z.val (Sum.elim v (X.D ∘ ι) k f.1 / f.1) := fun f k => (ε.val _ ((hmem f.1 f.2).2.2 k)).2
    have h := quotient (↥Φ) (↥Φ') (Fin r) (Fin r ⊕ ArithmeticCarrier_10 ε) μ ℚ (surjectiveIffValuation w) A A'
      (fun f => ⟨ε.j f, hGood f f.2⟩) m (hRangeIdentity_64 w).1 (hLiftConditionDerivation w).1 ?_ ?_
    · have e1 : (fun α => A α ∘ Sum.inl) = fun f : ↥Φ => if X.CharZeroCondition_4 E w f then X.row v f else 0 := by
        funext f
        simp only [A]
        split_ifs <;> rfl
      have e2 : (fun α => A' α ∘ Sum.inl) =
          fun f : ↥Φ' => if X'.CharZeroCondition_4 E w f then X'.row (derivationInProof_25 ε v) f else 0 := by
        funext f
        simp only [A']
        split_ifs <;> rfl
      rw [e1, e2] at h
      exact h
    · intro f a'
      dsimp only [A, A']
      by_cases hf : X.CharZeroCondition_4 E w f
      · rw [if_pos ((hallImpl f).2 hf), if_pos hf]
        rcases a' with b | i
        · have h1 := mulLeAdd f (.inl b)
          simp only [Sum.elim_inl, map_div₀] at h1
          simpa [EtaleCoordinates.row, f1, m] using h1
        · simp [EtaleCoordinates.row, f2, m, valueEqZero_2]
      · rw [if_neg (mt (hallImpl f).1 hf), if_neg hf]
        simp
    · intro f b
      dsimp only [A, A']
      by_cases hf : X.CharZeroCondition_4 E w f
      · rw [if_pos ((hallImpl f).2 hf), if_pos hf]
        have h1 := mulLeAdd f (.inr b)
        simp only [Sum.elim_inr, map_div₀] at h1
        simpa [EtaleCoordinates.row, f3Impl] using h1
      · rw [if_neg (mt (hallImpl f).1 hf), if_neg hf]
        rfl
  obtain ⟨hfaImpl, hsa⟩ := Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants.TopologicalSpaceCondition_4.supportEqLog (fun w => (hRangeIdentity_64 w).1) (fun w => (hRangeIdentity_62 w).1) hExpansionSizes hLogIdentity_83
  obtain ⟨hfa', hHbasis⟩ := Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants.TopologicalSpaceCondition_4.supportEqLog (fun w => (hLiftConditionDerivation w).1) (fun w => (hSwapEqBy w).1) hLevelBound_2 hFinitePlace_2
  have hsum := liftCondition_22
    (fun w => X.matrixDet_6 E Φ (Sum.elim v (X.D ∘ ι)) w * X'.matrixDet_6 E Φ' (derivationInProof_25 ε v) w)
    (fun w => X'.matrixDet_6 E Φ' (derivationInProof_99 ε v ι) w * X.matrixDet_6 E Φ v w) 0 (G submoduleInProof_35) 0 1 one_ne_zero hfaImpl hfa'
    fun w => ⟨mul_pos (hRangeIdentity_64 w).1 (hRangeIdentity_62 w).1, mul_pos (hLiftConditionDerivation w).1 (hSwapEqBy w).1, by
      rw [oneIdentity_62, one_mul, pow_zero, mul_one]
      exact hloc w⟩
  have key : X.integralIdentity E Φ (Sum.elim v (X.D ∘ ι)) + X'.integralIdentity E Φ' (derivationInProof_25 ε v) ≤
      X'.integralIdentity E Φ' (derivationInProof_99 ε v ι) + X.integralIdentity E Φ v + G submoduleInProof_35 := by
    rw [hsa, hHbasis] at hsum
    simp only [Nat.cast_zero, zero_mul, add_zero] at hsum
    exact hsum
  have hFoldrIdentity_2 := (foldrInProof_3 X g _ _ hX.1 hElimIdentity_29).1
  have hCardEqBy_40 := (foldrInProof_3 X' g' _ _ hX'.1 hDerivationIdentity_11).1
  have hs := gBound_12 hX.1
  have hs' := gBound_12 hX'.1
  have coeffInProof_58 : card ↥Φ ≤ g := by rw [Fintype.card_coe]; exact hΦ.1.1
  have hCardEqCardCoe_2 : card ↥Φ' ≤ g' := by rw [Fintype.card_coe]; exact latticeInProof_18.1.1
  rw [Fintype.card_sum, Fintype.card_fin] at hFoldrIdentity_2
  have hNle : submoduleInProof_35 ≤ 4 * g' := by
    rw [hNBound_4, Fintype.card_fin]
    omega
  have hN : (G submoduleInProof_35 : ℝ) ≤ G' g' := by
    have h4 : 4 * g' ≤ G^[3] g' :=
      hG.mulLeMax (by have := hG.powBoundInProof_7 g'; omega) (hG.bLePow 2 g')
    have h5 : G submoduleInProof_35 ≤ G^[4] g' := (hG.1 hNle).trans (hG.powBoundInProof_4 h4)
    exact_mod_cast hGG'.le h5 (by norm_num)
  show X.integralIdentity E Φ X.D - X.integralIdentity E Φ v ≤ X'.integralIdentity E Φ' X'.D - X'.integralIdentity E Φ' v' + G' g'
  rw [hVolumeIdentity_3, hIntegralIdentityIdentity_7, hIntegralIdentityIdentity_11]
  linarith

end Arithmetic.V.EffectiveLogDerivatives.PlaceDeterminants
