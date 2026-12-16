module
public import P.NumberFieldHouses.PlaneModels.SingleNonnegWithZero

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace AlgebraicFunctionFields.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

variable (k F) in
def submoduleValuationSubring : Submodule F (valuationSubringInProof k F → F) where
  carrier := {α | ∃ D, α ∈ AdImpl D}
  zero_mem' := ⟨0, zero_mem _⟩
  add_mem' := fun ⟨D, a⟩ ⟨E, b⟩ => ⟨D ⊔ E, fun P => Valuation.map_add_le _
    ((a P).trans (WithZero.exp_le_exp.2 (le_sup_left (a := D) P)))
    ((b P).trans (WithZero.exp_le_exp.2 (le_sup_right (a := D) P)))⟩
  smul_mem' f α := fun ⟨D, a⟩ => by
    rcases eq_or_ne f 0 with rfl | h
    · exact ⟨0, by simp⟩
    · exact ⟨D - natDegreeBound k f, fun P => by
        simpa [P.subtypeIdentity h, valuationIdentityIdentity_3, sub_eq_neg_add] using mul_le_mul_right (a P) (P.1 f)⟩

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem matEqMul {D E : Dv k F} {f : F} {α} (hf : f ∈ pImpl D) (h : α ∈ AdImpl E) : f • α ∈ AdImpl (D + E) :=
  fun P => by simpa using mul_le_mul' (hf P) (h P)

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem withZeroExpLeExpLe_2 {D E : Dv k F} (h : D ≤ E) : AdImpl D ≤ AdImpl E :=
  fun _ a P => (a P).trans (WithZero.exp_le_exp.2 (h P))

theorem smulDefSmulMemMem (f : F) : (fun _ => f) ∈ submoduleValuationSubring k F := by
  simpa [Pi.smul_def] using (submoduleValuationSubring k F).smul_mem f (x := fun _ => 1) ⟨0, fun P => by simp⟩

def submoduleInProof_160 (D : Dv k F) : Submodule k (submoduleValuationSubring k F) :=
  (AdImpl D ⊔ LinearMap.range (LinearMap.pi fun _ => LinearMap.id)).comap
    ((submoduleValuationSubring k F).subtype.restrictScalars k)

theorem submoduleIffSub {D : Dv k F} {α : submoduleValuationSubring k F} : α ∈ submoduleInProof_160 D ↔ ∃ f : F, (α.1 - fun _ => f) ∈ AdImpl D :=
  Submodule.mem_sup.trans ⟨fun ⟨_, a, _, ⟨f, b⟩, e⟩ => ⟨f, by
    rwa [show α.1 - (fun _ => f) = _ from sub_eq_of_eq_add (b ▸ e.symm)]⟩,
    fun ⟨f, h⟩ => ⟨_, h, _, ⟨f, rfl⟩, sub_add_cancel _ _⟩⟩

open Classical in
theorem submoduleIdentity_199 (D : Dv k F) (P : valuationSubringInProof k F) : ∃ e, submoduleInProof_160 (D + mvPolynomialEqAeval P) = submoduleInProof_160 D ⊔ k ∙ e ∧
    canonicalHeights_2 (D + mvPolynomialEqAeval P) = canonicalHeights_2 D + (if e ∈ submoduleInProof_160 D then 1 else 0) := by
  classical
  have hvImpl : P.1 (P.u ^ (-(D P + 1))) = WithZero.exp (D P + 1) := by
    rw [map_zpow₀, P.withZeroIdentity.1, ← WithZero.exp_zsmul]
    simp
  have he : Pi.single P (P.u ^ (-(D P + 1))) ∈ AdImpl (D + mvPolynomialEqAeval P) := fun Q => by
    rcases eq_or_ne Q P with rfl | c
    · simp only [Pi.single_eq_same, hvImpl]
      simp
    · simp [c]
  have sp : ∀ α ∈ AdImpl (D + mvPolynomialEqAeval P), ∃ a : k, α - a • (Pi.single P (P.u ^ (-(D P + 1))) : valuationSubringInProof k F → F) ∈ AdImpl D :=
    fun α h => ⟨P.ev (α P / P.u ^ (-(D P + 1))), fun Q => by
      rcases eq_or_ne Q P with rfl | c
      · have n : Q.u ^ (-(D Q + 1)) ≠ 0 := zpow_ne_zero _ Q.withZeroIdentity.2.2
        have := Q.specMapIdentity (f := α Q / Q.u ^ (-(D Q + 1))) (by
          rw [map_div₀, hvImpl, div_le_one₀ WithZero.exp_pos]
          simpa using h Q)
        rw [div_sub' n, map_div₀, hvImpl, div_lt_one₀ WithZero.exp_pos, WithZero.exp_add, mul_comm (_ ^ _),
          ← Algebra.smul_def] at this
        simpa using (WithZero.lt_mul_exp_iff_le (by simp)).1 this
      · simpa [c, c.symm] using h Q⟩
  have le : D ≤ D + mvPolynomialEqAeval P := le_add_of_nonneg_right (by simp)
  refine ⟨⟨_, _, he⟩, le_antisymm (fun α h => ?_) (sup_le (Submodule.comap_mono
    (sup_le_sup_right (withZeroExpLeExpLe_2 le) _)) ((Submodule.span_singleton_le_iff_mem _ _).2
      (submoduleIffSub.2 ⟨0, by simpa [← Pi.zero_def] using he⟩))), ?_⟩
  · obtain ⟨f, hf⟩ := submoduleIffSub.1 h
    obtain ⟨a, ha⟩ := sp _ hf
    rw [← sub_add_cancel α (a • ⟨_, _, he⟩)]
    exact Submodule.add_mem_sup (submoduleIffSub.2 ⟨f, by rwa [sub_right_comm] at ha⟩)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have b := canonicalHeightsBound (D + mvPolynomialEqAeval P) P
  rw [add_sub_cancel_right] at b
  split_ifs with c
  · obtain ⟨f, hf⟩ := submoduleIffSub.1 c
    refine b.2.antisymm (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (withZeroExpLeExpLe le) fun e => ?_))
    have : (fun _ => f) ∈ AdImpl D := e.ge (by simpa using sub_mem he (withZeroExpLeExpLe_2 le hf) : (fun _ => f) ∈ AdImpl (D + mvPolynomialEqAeval P))
    have := (by simpa using add_mem hf this : Pi.single P (P.u ^ (-(D P + 1))) ∈ AdImpl D) P
    rw [Pi.single_eq_same, hvImpl, WithZero.exp_le_exp] at this
    omega
  · refine (Submodule.finrank_mono fun f hf => ?_).antisymm b.1
    obtain ⟨a, ha⟩ := sp (fun _ => f) hf
    rcases eq_or_ne a 0 with rfl | a0
    · exact (by simpa using ha : (fun _ => f) ∈ AdImpl D)
    · refine (c ((Submodule.smul_mem_iff _ a0).1 (submoduleIffSub.2 ⟨f, ?_⟩))).elim
      simpa using neg_mem ha

theorem submoduleEqTop_20 {D : Dv k F} (h : (canonicalHeights_2 D : ℤ) + genusImpl k F = D.degree + 1) : submoduleInProof_160 D = ⊤ := by
  have a : ∀ (l : Multiset (valuationSubringInProof k F)), 0 ≤ (l.map mvPolynomialEqAeval).sum ∧ submoduleInProof_160 (D + (l.map mvPolynomialEqAeval).sum) = submoduleInProof_160 D := fun l => by
    induction l using Multiset.induction_on with
    | empty => simp
    | cons P l ih =>
      have p0 : (0 : Dv k F) ≤ mvPolynomialEqAeval P := by simp
      rw [Multiset.map_cons, Multiset.sum_cons, add_comm (mvPolynomialEqAeval P), ← add_assoc]
      refine ⟨add_nonneg ih.1 p0, ?_⟩
      obtain ⟨e, e₁, e₂⟩ := submoduleIdentity_199 (D + (l.map mvPolynomialEqAeval).sum) P
      have b := canonicalHeightsEqDegree_2 (le_add_of_nonneg_right ih.1) h
      have c := canonicalHeightsEqDegree_2 ((le_add_of_nonneg_right ih.1).trans (le_add_of_nonneg_right p0)) h
      rw [map_add _ _ (mvPolynomialEqAeval P), Finsupp.degree_single, e₂] at c
      split_ifs at c with m
      · rw [e₁, sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 m), ih.2]
      · omega
  refine eq_top_iff.2 fun α _ => ?_
  obtain ⟨E, hE⟩ := α.2
  have n : 0 ≤ D ⊔ E - D := sub_nonneg.2 le_sup_left
  obtain ⟨y, hy⟩ := finsuppIdentity_40 n (Int.toNat_of_nonneg (Finset.sum_nonneg fun P _ => n P)).symm
  rw [← (a (Finset.univ.val.map y)).2, Multiset.map_map]
  refine submoduleIffSub.2 ⟨0, ?_⟩
  rw [show D + (Multiset.map (mvPolynomialEqAeval ∘ y) Finset.univ.val).sum = D ⊔ E from
    (congrArg _ hy.symm).trans (add_sub_cancel _ _)]
  simpa [← Pi.zero_def] using withZeroExpLeExpLe_2 le_sup_right hE

theorem finiteDimensionalEqDegree (D : Dv k F) : FiniteDimensional k (submoduleInProof_160 D).dualAnnihilator ∧
    (canonicalHeights_2 D : ℤ) + genusImpl k F = D.degree + 1 + finrank k (submoduleInProof_160 D).dualAnnihilator := by
  suffices h : FiniteDimensional k (submoduleValuationSubring k F ⧸ submoduleInProof_160 D) ∧
      (canonicalHeights_2 D : ℤ) + genusImpl k F = D.degree + 1 + finrank k (submoduleValuationSubring k F ⧸ submoduleInProof_160 D) by
    have := h.1
    have e := (submoduleInProof_160 D).dualQuotEquivDualAnnihilator
    exact ⟨e.finiteDimensional, by rw [← e.finrank_eq, Subspace.dual_finrank_eq, h.2]⟩
  obtain ⟨N, hN⟩ := genusGenus (k := k) (F := F)
  obtain ⟨P⟩ : Nonempty (valuationSubringInProof k F) := inferInstance
  obtain ⟨n, hn⟩ : ∃ n : ℕ, N ≤ D.degree + n := ⟨(N - D.degree).toNat, by omega⟩
  induction n generalizing D with
  | zero =>
    have := hN D (by simpa using hn)
    rw [submoduleEqTop_20 this]
    exact ⟨inferInstance, by simp [this, finrank_zero_of_subsingleton]⟩
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (D + mvPolynomialEqAeval P) (by simp; omega)
    obtain ⟨e, e₁, e₂⟩ := submoduleIdentity_199 D P
    have q := Submodule.quotientQuotientEquivQuotientSup (submoduleInProof_160 D) (k ∙ e)
    rw [e₁] at a b
    rw [Submodule.map_span, Set.image_singleton] at q
    have := q.symm.finiteDimensional
    have f := Module.Finite.of_submodule_quotient (k ∙ (submoduleInProof_160 D).mkQ e)
    refine ⟨f, ?_⟩
    rw [← Submodule.finrank_quotient_add_finrank (k ∙ (submoduleInProof_160 D).mkQ e), q.finrank_eq]
    rw [map_add, Finsupp.degree_single, e₂] at b
    split_ifs at b with m
    · rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 m, Submodule.span_zero_singleton,
        finrank_bot]
      omega
    · rw [Submodule.mkQ_apply, finrank_span_singleton (mt (Submodule.Quotient.mk_eq_zero _).1 m)]
      omega

def dualInProof_5 (ω : Dual k (submoduleValuationSubring k F)) : F →ₗ[k] Dual k (submoduleValuationSubring k F) where
  toFun f := ω ∘ₗ DistribSMul.toLinearMap k _ f
  map_add' a b := by ext; simp [add_smul]
  map_smul' c a := by ext; simp

theorem dualIdentity_3 (ω : Dual k (submoduleValuationSubring k F)) (f : F) (α) : dualInProof_5 ω f α = ω (f • α) := rfl

theorem valueEqZero_537 {ω : Dual k (submoduleValuationSubring k F)} {D : Dv k F} : ω ∈ (submoduleInProof_160 D).dualAnnihilator ↔
    (∀ f, ω ⟨_, smulDefSmulMemMem f⟩ = 0) ∧ ∀ α : submoduleValuationSubring k F, α.1 ∈ AdImpl D → ω α = 0 := by
  rw [Submodule.mem_dualAnnihilator]
  refine ⟨fun h => ⟨fun f => h _ (submoduleIffSub.2 ⟨f, by simp⟩), fun α a =>
    h _ (submoduleIffSub.2 ⟨0, by simpa [← Pi.zero_def] using a⟩)⟩, fun h α a => ?_⟩
  obtain ⟨f, hf⟩ := submoduleIffSub.1 a
  simpa [h.1] using h.2 (α - ⟨_, smulDefSmulMemMem f⟩) hf

theorem dualMemSubmodule {ω : Dual k (submoduleValuationSubring k F)} {D B : Dv k F} (h : ω ∈ (submoduleInProof_160 D).dualAnnihilator) {f : F}
    (hf : f ∈ pImpl B) : dualInProof_5 ω f ∈ (submoduleInProof_160 (D - B)).dualAnnihilator :=
  valueEqZero_537.2 ⟨fun g => (valueEqZero_537.1 h).1 (f * g), fun α a => (valueEqZero_537.1 h).2 _
    (by simpa using matEqMul hf a)⟩

theorem injectiveDual {ω : Dual k (submoduleValuationSubring k F)} (h : ω ≠ 0) : Function.Injective (dualInProof_5 ω) :=
  (injective_iff_map_eq_zero _).2 fun f e => by_contra fun c => h (LinearMap.ext fun α => by
    simpa [dualIdentity_3, c] using LinearMap.congr_fun e (f⁻¹ • α))

theorem dualIdentity_2 {ω ω' : Dual k (submoduleValuationSubring k F)} {D : Dv k F} (h : ω ∈ (submoduleInProof_160 D).dualAnnihilator)
    (h' : ω' ∈ (submoduleInProof_160 D).dualAnnihilator) (h₀ : ω ≠ 0) : ∃ f, dualInProof_5 ω f = ω' := by
  obtain ⟨P⟩ : Nonempty (valuationSubringInProof k F) := inferInstance
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = |D.degree| + 3 * genusImpl k F + 1 := ⟨_, rfl⟩
  let B := Finsupp.single P n
  let L := ((dualInProof_5 ω ∘ₗ (pImpl B).subtype).coprod (dualInProof_5 ω' ∘ₗ (pImpl B).subtype)).codRestrict
    (submoduleInProof_160 (D - B)).dualAnnihilator fun x => add_mem (dualMemSubmodule h x.1.2) (dualMemSubmodule h' x.2.2)
  obtain ⟨_, a⟩ := finiteDimensionalEqDegree (D - B)
  have b := degreeLeGenus B
  have d := le_abs_self D.degree
  have d' := neg_abs_le D.degree
  rw [canonicalHeights_2, botIdentity_4 (by simp [B]; omega), finrank_bot] at a
  obtain ⟨x, x₁, x₂⟩ := (Submodule.ne_bot_iff _).1 (L.ker_ne_bot_of_finrank_lt (by
    rw [finrank_prod]
    simp [B, canonicalHeights_2] at a b ⊢
    omega))
  replace x₁ : dualInProof_5 ω x.1 + dualInProof_5 ω' x.2 = 0 := congrArg Subtype.val x₁
  have g0Impl : x.2.1 ≠ 0 := fun z => x₂ (Prod.ext (Subtype.ext (injectiveDual h₀ (by simpa [z] using x₁)))
    (Subtype.ext z))
  refine ⟨-(x.1 / x.2), LinearMap.ext fun α => ?_⟩
  have := LinearMap.congr_fun x₁ (x.2.1⁻¹ • α)
  simp only [LinearMap.add_apply, dualIdentity_3, smul_inv_smul₀ g0Impl, smul_smul, LinearMap.zero_apply] at this
  rw [dualIdentity_3, neg_smul, map_neg, div_eq_mul_inv, neg_eq_of_add_eq_zero_right this]

theorem valuationSubringIdentity_2 : ∃ (ω : (valuationSubringInProof k F → F) →ₗ[k] k) (W : Dv k F), ValuationSubringConstKillKData ω W := by
  classical
  obtain ⟨P⟩ : Nonempty (valuationSubringInProof k F) := inferInstance
  obtain ⟨_, a⟩ := finiteDimensionalEqDegree (Finsupp.single P (-2) : Dv k F)
  rw [canonicalHeights_2, botIdentity_4 (by simp), finrank_bot, Finsupp.degree_single] at a
  obtain ⟨ω, w₁, w₂⟩ := (Submodule.ne_bot_iff (submoduleInProof_160 (Finsupp.single P (-2))).dualAnnihilator).1
    fun e => by
      rw [e, finrank_bot] at a
      omega
  obtain ⟨N, hN⟩ := genusGenus (k := k) (F := F)
  obtain ⟨_, ⟨W, hW, rfl⟩, valuationBound⟩ := Int.exists_greatest_of_bdd
    (P := fun n => ∃ D : Dv k F, ω ∈ (submoduleInProof_160 D).dualAnnihilator ∧ D.degree = n)
    ⟨N, by
      rintro _ ⟨D, h, rfl⟩
      by_contra c
      rw [submoduleEqTop_20 (hN D (by omega)), Submodule.dualAnnihilator_top] at h
      exact w₂ h⟩ ⟨_, _, w₁, rfl⟩
  obtain ⟨ω', e⟩ := LinearMap.exists_extend (p := (submoduleValuationSubring k F).restrictScalars k) ω
  have e' : ∀ α : submoduleValuationSubring k F, ω' α = ω α := LinearMap.congr_fun e
  refine ⟨ω', W, fun f => (e' ⟨_, smulDefSmulMemMem f⟩).trans ((valueEqZero_537.1 hW).1 f), fun D => ⟨fun h => ?_,
    fun h α a => (e' ⟨α, _, a⟩).trans ((valueEqZero_537.1 hW).2 _ (withZeroExpLeExpLe_2 h a))⟩⟩
  refine le_sup_left.trans (dEqE le_sup_right (valuationBound _ ⟨_, valueEqZero_537.2 ⟨(valueEqZero_537.1 hW).1,
    fun α a => ?_⟩, rfl⟩)).ge
  have b : (fun Q => if W Q ≤ D Q then α.1 Q else 0) ∈ AdImpl D := fun Q => by
    by_cases c : W Q ≤ D Q
    · simpa [c] using a Q
    · simp [c]
  have := (valueEqZero_537.1 hW).2 (α - ⟨_, _, b⟩) fun Q => by
    by_cases c : W Q ≤ D Q
    · simp [c]
    · simpa [c, (not_le.1 c).le] using a Q
  rwa [map_sub, ← e' ⟨_, _, b⟩, h _ b, sub_zero] at this

theorem ValuationSubringConstKillKData.canonInProof {ω : (valuationSubringInProof k F → F) →ₗ[k] k} {W : Dv k F} (h : ValuationSubringConstKillKData ω W) : BaseBaseIsAlgebraicYData W := fun D => by
  let ω' : Dual k (submoduleValuationSubring k F) := ω ∘ₗ (submoduleValuationSubring k F).subtype.restrictScalars k
  have m : ∀ E, ω' ∈ (submoduleInProof_160 E).dualAnnihilator ↔ E ≤ W := fun E => valueEqZero_537.trans
    ((and_iff_right h.const).trans (Iff.trans ⟨fun a α b => a ⟨α, _, b⟩ b, fun a α => a α⟩ (h.kill E)))
  obtain ⟨P⟩ : Nonempty (valuationSubringInProof k F) := inferInstance
  have n : ω' ≠ 0 := fun z => by simpa using (m (W + mvPolynomialEqAeval P)).1 (z ▸ zero_mem _) P
  rw [(finiteDimensionalEqDegree D).2, canonicalHeights_2, (Submodule.equivMapOfInjective _ (injectiveDual n) _).finrank_eq]
  refine congrArg (fun U : Submodule k _ => D.degree + 1 + (finrank k U : ℤ))
    (le_antisymm (fun η a => ?_) ?_)
  · obtain ⟨f, rfl⟩ := dualIdentity_2 ((m _).2 inf_le_right) (Submodule.dualAnnihilator_anti
      (Submodule.comap_mono (sup_le_sup_right (withZeroExpLeExpLe_2 (inf_le_left (a := D))) _)) a) n
    refine Submodule.mem_map_of_mem ?_
    rcases eq_or_ne f 0 with rfl | pairIdentity
    · exact zero_mem _
    have := dualMemSubmodule a ((addIff_4 (D := natDegreeBound k f) (inv_ne_zero pairIdentity)).2 (by
      rw [← mulEqEval (inv_ne_zero pairIdentity) pairIdentity, inv_mul_cancel₀ pairIdentity, rangeIff_8.2 ⟨1, map_one _⟩]))
    rw [show dualInProof_5 (dualInProof_5 ω' f) f⁻¹ = ω' from LinearMap.ext fun α => by simp [dualIdentity_3, pairIdentity], m] at this
    rw [addIff_4 pairIdentity, ← add_sub_assoc, sub_nonneg, add_comm]
    exact sub_le_iff_le_add.1 this
  · rintro _ ⟨f, hf, rfl⟩
    simpa using dualMemSubmodule ((m W).2 le_rfl) hf

theorem BaseBaseIsAlgebraicYData.asIdealEqP {W : Dv k F} (h : BaseBaseIsAlgebraicYData W) :
    W.degree = 2 * (genusImpl k F : ℤ) - 2 ∧ canonicalHeights_2 W = genusImpl k F := by
  have a := h 0
  have b := h W
  rw [sub_zero, canonicalHeightsEqOne_2, map_zero] at a
  rw [sub_self, canonicalHeightsEqOne_2] at b
  omega

end AlgebraicFunctionFields.V

end
