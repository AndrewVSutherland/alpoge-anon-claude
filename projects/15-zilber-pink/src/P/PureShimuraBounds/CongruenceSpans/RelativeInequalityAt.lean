import P.PureShimuraBounds.CongruenceSpans.GeneralPosition
import P.PureShimuraBounds.ZariskiClosureBounds.AffineHeight
import P.PureShimuraBounds.ZariskiClosureBounds.MatrixEqSpan
import P.IntegralShimuraModels.HeckeFrobenius.OneLtLog
import P.IntegralShimuraModels.EtaleCompletions.InvMem

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M.hMap_29
open PureShimura PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions PureShimura.HeckeFrobenius Matrix MvPolynomial AckLeAckLtAckRightTheory
attribute [local irreducible] finrankEqSubmodule
variable {R R' : ℕ} {V V' : ValuationSubring ℂ} {κ ι : Type}
section
variable {α β γ : Type} [LstSubgroupCondition ℂ α] [LstSubgroupCondition ℂ β] [LstSubgroupCondition ℂ γ] {a a' : α}
def SameValuationOrdering (V : ValuationSubring ℂ) (a : α) (V' : ValuationSubring ℂ) (a' : α) : Prop := ∀ i j : Option (LstSubgroupCondition.ι ℂ α),
  V.valuation (i.elim 1 (LstSubgroupCondition.e a)) ≤ V.valuation (j.elim 1 (LstSubgroupCondition.e a)) ↔ V'.valuation (i.elim 1 (LstSubgroupCondition.e a')) ≤ V'.valuation (j.elim 1 (LstSubgroupCondition.e a'))
def idealInProof_3 (χ : Finset (κ →₀ ℕ)) (V : ValuationSubring ℂ) (w : κ → ℂ) : Prop := (∀ i, V.valuation (w i) ≤ V.valuation 1) ∧
  ∃ c ∈ χ, ∀ i ∈ c.support, V.valuation 1 ≤ V.valuation (w i)
theorem SameValuationOrdering.evalIdentity_12 (h : SameValuationOrdering V a V' a') (χ : Finset (κ →₀ ℕ)) (k : κ → LstSubgroupCondition.ι ℂ α) : idealInProof_3 χ V (LstSubgroupCondition.e a ∘ k) ↔ idealInProof_3 χ V' (LstSubgroupCondition.e a' ∘ k) :=
  (forall_congr' fun i => h (some (k i)) none).and (exists_congr fun _ => and_congr_right' (forall₂_congr fun i _ => h none (some (k i))))
theorem algebraicIndependentEqZero (b : ContainsSpecialLinearImpl R) (c : contDiffAtEqFderiv ℂ α ≤ R) {G : α → Prop} (g : ElimCardValuationSubringCondition R G) {Φ : ValuationSubring ℂ → α → Prop}
    (φ : ∀ V a V' a', SameValuationOrdering V a V' a' → Φ V a → Φ V' a') (h : PrimeValuationSubringCondition fun _ V => ∀ a, G a → Φ V a) : Ab (A 2 R) fun _ V => ∀ a, G a → Φ V a := by
  have l := rBound_3 1 R
  have b' : 65536 ≤ R := b
  refine K.ForAllDataInProof.valuationEqOne_9 _ (fun V _ => ∀ a, G a → Φ V a) (b'.trans (rBound_3 2 R)) (fun w _ w' _ e s a' u => ?_) fun n => ?_
  · obtain ⟨a, e⟩ := K.ForAllDataInProof.intermediateFieldValuationSubring Unit α (A 1 R) (b'.trans l) (Nat.zero_le _) (c.trans l) w' () w () (fun P Q p q => (e P Q p q).symm) a'
    replace e : Eqv intermediateFieldInProof_21 (A 1 R) w' a' w a := eqvInProof_15 (a := ((), a')) (a' := ((), a)) e
    have k : ∀ i : Option (LstSubgroupCondition.ι ℂ α), matrixInProof_9 (A 1 R) (i.elim (C ((1 : ℤ) : ℂ)) X : MvPolynomial _ ℂ) ∧
        ∀ a : α, PureShimuraBounds.ev a (i.elim (C ((1 : ℤ) : ℂ)) X) = i.elim 1 (LstSubgroupCondition.e a) := by
      rintro (_ | i)
      exacts [⟨matrixMvPolynomial_4 (subringInProof_14 (abs_le.2 ⟨by omega, by omega⟩) (by omega)), fun _ => by simp [PureShimuraBounds.ev]⟩, ⟨matrixMvPolynomial_2 (by omega) i, fun _ => eval_X _⟩]
    refine φ _ a _ a' (fun i j => ?_) (s a (g () a' () a (fun P Q p q => ?_) u))
    · rw [← (k i).2, ← (k i).2, ← (k j).2, ← (k j).2]; exact (e _ _ (k i).1 (k j).1).symm
    · simpa [intermediateFieldInProof_21, intermediateFieldInProof_2, PureShimuraBounds.ev, sub_eq_zero] using e _ _ (matrixInProof_46 (primePadicAlgCl_2.matrixAck p q (by omega)) (powBoundUnfold b)) (matrixMvPolynomial_4 (subringCard (by omega)))
  obtain ⟨N, o, h⟩ := h
  obtain ⟨p, u, v⟩ := Nat.exists_infinite_primes (n + N + 1)
  have := (Ideal.span_singleton_prime (Int.natCast_ne_zero.2 v.ne_zero)).2 (Nat.prime_iff_prime_int.1 v)
  obtain ⟨W, w⟩ := distLeAdd.T.surjectiveIffValuation (Int.castRingHom ℂ).injective_int (.span {(p : ℤ)})
  replace w : W.valuation p < 1 := by simpa using (w p).2.2 (Ideal.mem_span_singleton_self _)
  exact ⟨p, v, by omega, W, w, h p v (Nat.not_dvd_of_pos_of_lt o (by omega)) W w⟩
theorem impAevalIff {b : β} (h : SubmoduleMatrixCondition ℂ R a b) (l : R ≤ R') : SubmoduleMatrixCondition ℂ R' a b := fun j => (h j).imp fun _ h => ⟨matrixInProof_46 h.1 l, h.2⟩
theorem renameInr_2 {b : β} {c : γ} (h : SubmoduleMatrixCondition ℂ R b c) : SubmoduleMatrixCondition ℂ R (a, b) c := fun j => by
  obtain ⟨P, p, q, t, u⟩ := h j
  have e : ∀ t : ℂ, PureShimuraBounds.ev ((a, b), t) (rename (Sum.map .inr id) P) = PureShimuraBounds.ev (b, t) P := fun t =>
    (eval_rename _ _ P).trans (congrArg (eval · P) (funext fun i => by cases i <;> rfl))
  exact ⟨_, submoduleRename (Sum.inr_injective.sumMap Function.injective_id) p, (e _).trans q, t, (e t).trans_ne u⟩
theorem cardIdentity_17 [Fintype κ] : contDiffAtEqFderiv ℂ (κ → ℂ) = Fintype.card κ := (Fintype.card_prod κ Unit).trans (by simp)
theorem cardIdentity_32 [Fintype κ] [Fintype ι] (p : Fintype.card κ ≤ R) (q : Fintype.card ι ≤ R) : contDiffAtEqFderiv ℂ ((κ → ℂ) × (ι → ℂ)) ≤ A 1 R :=
  (Fintype.card_sum.trans_le (add_le_add (cardIdentity_17.trans_le p) (cardIdentity_17.trans_le q))).trans
    (le_trans (by omega) ((primePadicAlgCl_2.hasDerivAtGtAeval le_rfl).trans (ack_le_ack (by omega) (le_refl R))))
end
theorem transLtSubgroup {P} (h : Ab R P) (l : R ≤ R') : Ab R' P := fun p a b => h p a (l.trans_lt b)
variable {T T₁ : subgroupInProof} {m m' : T.AlgebraicNumbersMatrixIntermediate} {f : T.R} {x : T.X}
theorem modelInProof_7 (h : modelInProof_2 m R) (l : R ≤ R') : modelInProof_2 m R' := ⟨le_trans h.1 l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l,
  h.2.2.2.2.1.trans l, fun _ _ _ _ e => h.2.2.2.2.2 _ _ _ _ (primePadicAlgCl_2.eqvInProof_10 e l)⟩
theorem impImpLeft (h : SubringMonoCondition m R f) (l : R ≤ R') : SubringMonoCondition m R' f :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).imp fun _ k => ⟨matrixInProof_46 k.1 l, k.2⟩, h.2.2.2⟩
theorem supportIff : m.Pt V x ↔ idealInProof_3 m.χ V (inlEqPow m x) := by
  simp only [idealInProof_3, map_one, AlgebraicNumbersMatrixIntermediate.Pt, ← V.valuation_le_one_iff]
  refine and_congr_right fun h => exists_congr fun c => and_congr_right' ?_
  simp only [AlgebraicNumbersMatrixIntermediate.optionEquivLeftEqZero, Finsupp.prod, map_prod, map_pow]
  exact (Finset.prod_eq_one_iff_of_le_one' fun i _ => pow_le_one₀ zero_le' (h i)).trans (forall₂_congr fun i a =>
    (pow_eq_one_iff_of_nonneg zero_le' (Finsupp.mem_support_iff.1 a)).trans (h i).ge_iff_eq.symm)
theorem botMembership {m₁ : T₁.AlgebraicNumbersMatrixIntermediate} (φ : T.R →ₐ[AlgebraicNumbersImpl] T₁.R) (a : ∀ i, φ (m.z i) ∈ m₁.B V ⊥) (h : f ∈ m.B V ⊥) : φ f ∈ m₁.B V ⊥ :=
  have k : ∀ f ∈ m.A V ⊤, φ f ∈ m₁.B V ⊥ := m.powBoundInProof_5 (S := (m₁.B V ⊥).comap (φ : T.R →+* T₁.R))
    (fun c h => show φ _ ∈ m₁.B V ⊥ from φ.commutes c ▸ m₁.topBound bot_le (m₁.supportedMembership h)) a
  m₁.valuationBound_12.2 ⟨fun g u => by rw [Subgroup.mem_bot.1 u, map_one]; rfl, isIntegral_trans (A := integralClosure (m₁.A V ⊤) T₁.R) _
    ((m.valuationBound_12.1 h).2.map_of_comp_eq (((φ : T.R →+* T₁.R).comp (m.A V ⊤).subtype).codRestrict _ fun b => (m₁.valuationBound_12.1 (k _ b.2)).2)
      (φ : T.R →+* T₁.R) rfl)⟩
theorem rangeInclusion (g : T.G) (f : T.R) : T.ρ g (T.ρ g⁻¹ f) = f := by rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
theorem mvPolynomialGerm (g : T.G) (x : T.X) (f : T.R) : T.ev x (T.ρ g⁻¹ f) = T.ev (g • x) f := by rw [← T.algebraicNumbersIdentity g, rangeInclusion]
theorem ringHomBound (m : T.AlgebraicNumbersMatrixIntermediate) (f : T.R) (x : T.X) : {b | ∃ y, inlEqPow m y = inlEqPow m x ∧ T.ev y f = b}.Finite := by
  obtain ⟨P, a, b, c⟩ := m.existsMvPolynomialAeval_2 f
  refine (Polynomial.finite_setOf_isRoot (a.map (T.ev x : T.R →+* ℂ)).ne_zero).subset ?_
  rintro _ ⟨y, e, rfl⟩
  rw [show P.map (T.ev x : T.R →+* ℂ) = P.map (T.ev y : T.R →+* ℂ) from Polynomial.ext fun n => by
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    exact Algebra.adjoin_le (S := AlgHom.equalizer (T.ev x) (T.ev y)) (by rintro _ ⟨i, rfl⟩; exact (congrFun e i).symm) ((m.full _).1 (c n).1)]
  exact Polynomial.IsRoot.map b
variable {F : ℕ → ℕ} (g : submoduleCompletion F)
include g
theorem relIntermediateField (j : ℕ) (x : ℕ) (h : j ≤ 9 := by omega) : A j x ≤ F x := (monotoneInProof_5 h x).trans (g.le x)
theorem rangeIdentity_2 (j : ℕ) (h : j ≤ 99 := by omega) : F^[j] R ≤ casesZero F R := Function.monotone_iterate_of_id_le (relIntermediateField g 0) h R
theorem grImpl (subInProof_11 : AddSubgroupMatrixCondition_2 F) (h : modelInProof_2 m R) [Fintype ι] (u : ι → T.R) (c : Fintype.card ι ≤ R) (s : ∀ i, SubringMonoCondition m R (u i))
    (Φ : ValuationSubring ℂ → (m.κ → ℂ) × (ι → ℂ) → Prop) (φ : ∀ V a V' a', SameValuationOrdering V a V' a' → Φ V a → Φ V' a')
    (a : PrimeValuationSubringCondition fun _ V => ∀ x, Φ V (inlEqPow m x, fun i => T.ev x (u i))) : Ab (F (F R)) fun _ V => ∀ x, Φ V (inlEqPow m x, fun i => T.ev x (u i)) :=
  fun p b d V e x => transLtSubgroup (algebraicIndependentEqZero (le_trans h.1 (relIntermediateField g 0 R)) ((cardIdentity_32 h.2.1 c).trans (relIntermediateField g 1 R)) (subInProof_11 T m R h ι u c s) φ
    (ValuationMapSumLtTheory.isAlgebraicAdjoin_8 a fun _ _ k => Set.forall_mem_range.2 k)) (relIntermediateField g 2 _) p b d V e _ ⟨x, rfl⟩
theorem logHeightBound (subInProof_11 : AddSubgroupMatrixCondition_2 F) : IsAlgClosedMvPolynomialCondition (casesZero F) := fun T m R h ι _ f u c a b P e o => by
  subst e
  exact transLtSubgroup (grImpl g subInProof_11 (modelInProof_7 h (relIntermediateField g 0 R)) (fun o : Option ι => o.elim f u) (Fintype.card_option.trans_le
    ((c.trans_lt (lt_ack_right 6 R)).trans_le (relIntermediateField g 1 R))) (by rintro (_ | i); exacts [impImpLeft a (relIntermediateField g 0 R), impImpLeft (b i) (relIntermediateField g 0 R)])
    (fun V w => ∃ i, V.valuation (w.2 none) ≤ V.valuation (w.2 (some i)))
    (fun _ _ _ _ k => .imp fun i => (k (some (.inr (none, ()))) (some (.inr (some i, ())))).1) o) (rangeIdentity_2 g 3)
theorem oneLtLog (topIdentity_2 : PureShimura.HeckeFrobenius.MvPolynomialSubgroupCondition) (en : GeneralPositionMatrixCondition F) (subInProof_11 : AddSubgroupMatrixCondition_2 F) : M.MvPolynomialSubgroupCondition (casesZero F) := fun T₁ m₁ R h T m L h' l p a b V c => by
  have e : ∀ V y j, (∃ t : ℂˣ, t.1 = L.s j y ∧ m.Pt V (t • L.l y)) ↔ idealInProof_3 m.χ V fun i => T₁.ev y (L.lam j (m.z i)) := fun V y j => by
    refine ⟨fun ⟨t, u, v⟩ => by simp only [ValuationMapSumLtTheory.aevalIdentity_92 L u]; exact supportIff.1 v, fun v => ?_⟩
    obtain ⟨c, u, w⟩ := v.2
    obtain ⟨i, k⟩ := Finsupp.support_nonempty_iff.2 fun o : c = 0 => m.hDegreeEqE.1.ne' ((m.hDegreeEqE.2 c u).symm.trans (by rw [o, map_zero]))
    have n : L.s j y ≠ 0 := fun o => by simpa [(L.ev.2 j 1 _ (m.z1Impl i)).2 y, o] using w i k
    simp only [ValuationMapSumLtTheory.aevalIdentity_92 L (t := .mk0 _ n) rfl] at v
    exact ⟨.mk0 _ n, rfl, supportIff.2 v⟩
  refine ⟨fun j f => botMembership _ fun i => transLtSubgroup ((en T₁ m₁ R h _).2 (l.2 j i)).2.1 (rangeIdentity_2 g 0) p a b V c, fun y k => ?_⟩
  exact (transLtSubgroup (grImpl g subInProof_11 (modelInProof_7 h (relIntermediateField g 0 R)) (fun i : Fin L.N × m.κ => L.lam i.1 (m.z i.2)) ((Fintype.card_prod _ _).trans_le
    ((primePadicAlgCl_2.ofIsomorphicEquiv ((Fintype.card_fin _).trans_le l.1) h'.2.1).trans ((powBoundUnfold (k := 1) h.1).trans (relIntermediateField g 1 R))))
    (fun i => impImpLeft (l.2 i.1 i.2) (relIntermediateField g 0 R)) (fun V w => idealInProof_3 m₁.χ V w.1 → ∃ j, idealInProof_3 m.χ V fun i => w.2 (j, i))
    (fun _ _ _ _ k u v => (u ((k.evalIdentity_12 _ fun i => .inl (i, ())).2 v)).imp fun j => (k.evalIdentity_12 _ fun i => .inr ((j, i), ())).1)
    (ValuationMapSumLtTheory.isAlgebraicAdjoin_8 (topIdentity_2 T T₁ m m₁ L).1 fun _ V k y u => (k.2 y (supportIff.2 u)).imp fun j => (e V y j).1)) (rangeIdentity_2 g 3) p a b V c y
      (supportIff.1 k)).imp fun j => (e V y j).2
end PureShimuraBounds.M.hMap_29
