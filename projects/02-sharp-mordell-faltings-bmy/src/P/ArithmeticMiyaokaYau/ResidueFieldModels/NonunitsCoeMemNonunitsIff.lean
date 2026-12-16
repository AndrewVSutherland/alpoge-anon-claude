import P.ArithmeticMiyaokaYau.ResidueFieldModels.RangeMemNonunits
import P.ArithmeticMiyaokaYau.ResidueFieldModels.SchemeDone

noncomputable section

namespace Arithmetic.Parshin.DerivationIntermediateFieldCondition

open FunctionFieldCurves DynamicalSetting Scheme IsLocalRing
open scoped Classical TensorProduct

section

variable {E K : Type} [Field E] [Field K] [Algebra E K] {Q : ValuationSubring E} {V : ValuationSubring K} {x : K}

theorem isLocalRingIffValuation_3 (h : Scheme.HermiteCondition Q V) {c : Q} : residue Q c = 0 ↔ algebraMap E K c ∈ V.nonunits := by
  rw [residue_eq_zero_iff, algebraMapIffNonunits h, ValuationSubring.coe_mem_nonunits_iff]

theorem isLocalRingIffValuation_2 (h : Scheme.HermiteCondition Q V) {c d : Q} (k : x - algebraMap E K c ∈ V.nonunits)
    (l : x - algebraMap E K d ∈ V.nonunits) : residue Q c = residue Q d := by
  rw [← sub_eq_zero, ← map_sub, isLocalRingIffValuation_3 h, AddSubgroupClass.coe_sub, map_sub]
  exact sub_sub_sub_cancel_left _ _ x ▸ sub_mem l k

theorem SupportedCondition.up {A B : Set E} (h : SupportedCondition A B) {S : Subring K} (hA : ∀ a ∈ A, algebraMap E K a ∈ V)
    (hB : ∀ a ∈ B, algebraMap E K a ∈ V) (hS : IsSaturatedImpl V S) (k : ∀ a ∈ B, algebraMap E K a ∈ S) :
    ∀ a ∈ A, algebraMap E K a ∈ S := fun a ha => by
  obtain ⟨s, s1, s2, s3Impl⟩ := h (V.comap (algebraMap E K)) hA hB a ha
  replace s2 : algebraMap E K s ∉ V.nonunits := mt (algebraMapIffNonunits fun _ => Iff.rfl).1 s2
  have := mul_mem (hS _ (k s s1) s2) (k _ s3Impl)
  rwa [map_mul, inv_mul_cancel_left₀ (xDistinct_6 s2).1] at this

def flat (V : ValuationSubring K) (D : Derivation E K K) : Subring K where
  carrier := {z | z ∈ V ∧ D z ∈ V.nonunits}
  mul_mem' a b := ⟨mul_mem a.1 b.1, D.leibniz _ _ ▸ add_mem (mulMemNonunits a.1 b.2) (mulMemNonunits b.1 a.2)⟩
  one_mem' := ⟨one_mem _, by simp⟩
  add_mem' a b := ⟨add_mem a.1 b.1, map_add D _ _ ▸ add_mem a.2 b.2⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  neg_mem' a := ⟨neg_mem a.1, map_neg D _ ▸ neg_mem a.2⟩

theorem isSaturatedFlat (D : Derivation E K K) : IsSaturatedImpl V (flat V D) := fun s a b =>
  ⟨(xDistinct_6 b).2, D.leibniz_inv s ▸ mulMemNonunits (neg_mem (pow_mem (xDistinct_6 b).2 2)) a.2⟩

end

structure Pt {F K₀ : Type} (K : Type) [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra K₀ K] [Algebra AlgebraicClosureCarrier K]
    {O : ValuationSubring F} {n : ℕ} (B : Fin n → Subalgebra O K₀) (Q : ValuationSubring AlgebraicClosureCarrier) where
  i : Fin n
  P : PlaceImpl AlgebraicClosureCarrier K
  π : B i →+* Q
  h : ∀ b : B i, algebraMap K₀ K b - algebraMap AlgebraicClosureCarrier K (π b) ∈ P.R.nonunits

theorem sMemEval : PositivityCountCondition := by
  intro hS hL polynomialMvPolynomial sc F K₀ _ _ _ _ hK K _ _ _ _ _ _ _ _ X d hadj hx hd O Q ι hO hQ hι n B θ δ S N G g hG hg r i e he hNeInProof
  replace polynomialMvPolynomial := fun j => polynomialMvPolynomial F K₀ hK K X d hadj hx hd O Q ι hO hQ hι (B j) (θ j) (S.patch j)
  replace sc := fun j => sc F K₀ hK K X d hadj hx hd O Q ι hO hQ hι (B j) (θ j) (S.patch j)
  have normLeC := ((evalEqUniv_2 hS hL).schemeInProof_3 F K₀ hK K X d hadj hx hd 2).1
  let φ := algebraMap K₀ K
  let c := algebraMap AlgebraicClosureCarrier K
  let A (j : Fin n) := ring K (B j : Set K₀) Q
  have mapDomainEqDegree : ∀ a, φ (algebraMap F K₀ a) = c (algebraMap F AlgebraicClosureCarrier a) := fun a =>
    (IsScalarTower.algebraMap_apply F K₀ K a).symm.trans (IsScalarTower.algebraMap_apply F AlgebraicClosureCarrier K a)
  have mBImpl : ∀ j, ∀ b ∈ B j, φ b ∈ A j := fun j b k => Subring.subset_closure (.inl ⟨b, k, rfl⟩)
  have mQ : ∀ j, ∀ a ∈ Q, c a ∈ A j := fun j b k => Subring.subset_closure (.inr ⟨b, k, rfl⟩)
  have le : ∀ j (T : Subring K), (∀ b ∈ B j, φ b ∈ T) → (∀ a ∈ Q, c a ∈ T) → A j ≤ T := fun j T a b =>
    Subring.closure_le.2 (Set.union_subset (fun _ ⟨x, k, e⟩ => e ▸ a x k) fun _ ⟨x, k, e⟩ => e ▸ b x k)
  have differentiableOnIdentity : ∀ W : ValuationSubring K, Scheme.HermiteCondition Q W → Scheme.HermiteCondition O (W.comap φ) := fun W h a =>
    (show φ _ ∈ W ↔ _ from mapDomainEqDegree a ▸ h _).trans (hQ a)
  have cm : ∀ (W : ValuationSubring K) a, φ a ∈ W.nonunits ↔ a ∈ (W.comap φ).nonunits := fun W a =>
    algebraMapIffNonunits fun _ => Iff.rfl
  have t0 : ∀ j, φ (θ j) ≠ 0 := fun j => (map_ne_zero φ).2 (S.patch j).ne
  have relBound_6 : ∀ i j (W : ValuationSubring K) T, (A i : Set K) ⊆ W → (A j : Set K) ⊆ W → IsSaturatedImpl W T → A j ≤ T → A i ≤ T :=
    fun i j W T a b s k => le i T ((S.relBound_6 i j).1.up (fun x l => a (mBImpl i x l)) (fun x l => b (mBImpl j x l)) s
      fun x l => k (mBImpl j x l)) fun x l => k (mQ j x l)
  have ratio : ∀ i j (W : ValuationSubring K), (A i : Set K) ⊆ W → (A j : Set K) ⊆ W → φ (θ i) / φ (θ j) ∈ W :=
    fun i j W a b => map_div₀ φ _ _ ▸ (S.relBound_6 i j).2 (W.comap φ) (fun x l => a (mBImpl i x l)) fun x l => b (mBImpl j x l)
  have aevalEqPolynomial : ∀ j (b : B j), X.D (φ b) / φ (θ j) = φ (δ j b) := fun j b => by rw [S.aevalEqPolynomial, map_div₀, hd]
  have gen : ∀ j (P : PlaceImpl AlgebraicClosureCarrier K), (A j : Set K) ⊆ P.R → (∃ b : B j, φ (δ j b) ∉ P.R.nonunits) ∧
      P.valuationIdentity (φ (θ j)) = -X.K P := fun j P h => by
    have o : SmoothCurve.Over F (P.R.comap φ) := fun a => show φ _ ∈ P.R from mapDomainEqDegree a ▸ P.hAlgebraMapMemR _
    have h' : (B j : Set K₀) ⊆ P.R.comap φ := fun x l => h (mBImpl j x l)
    obtain ⟨b, b1Impl, b2Impl⟩ := S.gen j _ o h'
    rw [← cm, map_div₀, ← hd] at b2Impl
    refine ⟨⟨⟨b, b1Impl⟩, aevalEqPolynomial j _ ▸ b2Impl⟩, ?_⟩
    obtain ⟨z, D, z1Impl, -, z2Impl, powMemAddSubmonoid, finCasesExacts, connInProof⟩ := aevalIff_4 hL X P
    have sp := closedCondition_4.yMemSubmodule_2 hS hK hadj
    have := (hS.fieldInProof F K₀ AlgebraicClosureCarrier K hK closedCondition_4.isAlgebraicInProof_39 hadj).1
    obtain ⟨y, y1Impl, y2, hRLeY⟩ := closedCondition_4.specMapIdentity_3 (F := F) hL sp X hx P (fun k => P.ne_top (eq_top_iff.2 fun a _ =>
      Submodule.span_induction (fun _ ⟨x, e⟩ => e ▸ (k.ge trivial : x ∈ P.R.comap φ)) (zero_mem _) (fun _ _ _ _ => add_mem)
        (fun a y _ l => Algebra.smul_def a y ▸ mul_mem (P.hAlgebraMapMemR a) l) (sp a))) z1Impl D z2Impl
    have l : φ _ ∈ P.R := (S.patch j).loc _ o h' y y1Impl
    rw [map_div₀, ← hd, powMemAddSubmonoid, hL.placeCondition_2, P.valuationIdentityIff (div_ne_zero (mul_ne_zero finCasesExacts y2) (t0 j)),
      P.valuationIdentityIdentity_2 hL.unfoldVAdd (mul_ne_zero finCasesExacts y2) (t0 j), hL.unfoldVAdd _ _ _ _ _ finCasesExacts y2] at l
    rw [powMemAddSubmonoid, mul_comm, mul_div_assoc] at b2Impl
    have := mt (mulMemNonunits (closedCondition_4.hcoordHderivMem hL P z1Impl D z2Impl _ (h' b1Impl))) b2Impl
    rw [← nonunitsIff hL, P.valuationIdentityIff (div_ne_zero finCasesExacts (t0 j)), P.valuationIdentityIdentity_2 hL.unfoldVAdd finCasesExacts (t0 j)] at this
    omega
  let _ : Algebra O Q := ι.toAlgebra
  have hAlgebraMapIdentity_31 : ∀ j (a : O), φ (algebraMap O (B j) a) = c (ι a) := fun j a => (mapDomainEqDegree a).trans (congrArg c (hι a).symm)
  let μ (j : Fin n) : Q ⊗[O] B j →ₐ[O] K := Algebra.TensorProduct.productMap
    { c.comp Q.subtype with commutes' := fun a => (congrArg c (hι a)).trans (IsScalarTower.algebraMap_apply F _ K a).symm }
    { φ.comp (B j).val.toRingHom with commutes' := fun a => (IsScalarTower.algebraMap_apply F K₀ K a).symm }
  have hMulIdentity_67 : ∀ j (a : Q) (b : B j), μ j (a ⊗ₜ b) = c a * φ b := fun _ _ _ => rfl
  have hInjectiveEqTensorProduct : ∀ j, Function.Injective (μ j) := fun j => (injective_iff_map_eq_zero _).2 fun τ h => by
    obtain ⟨k, a, b, rfl⟩ := TensorProduct.exists_sum_tmul_eq τ
    simpa [TensorProduct.smul_tmul'] using (sc j).2 _ (TensorProduct.mk O Q (B j) 1).toAddMonoidHom
      (fun a b => (TensorProduct.tmul_smul a 1 b).trans (algebraMap_smul Q a _).symm) k a b
      (by simpa only [map_sum, hMulIdentity_67, Algebra.smul_def] using h)
  have μs : ∀ j, ∀ a ∈ A j, ∃ τ, μ j τ = a := fun j => le j (μ j).toRingHom.range
    (fun b k => ⟨1 ⊗ₜ ⟨b, k⟩, by simpa using hMulIdentity_67 j 1 ⟨b, k⟩⟩) fun a k => ⟨⟨a, k⟩ ⊗ₜ 1, by simpa using hMulIdentity_67 j ⟨a, k⟩ 1⟩
  choose V hV using fun P : PlaceImpl AlgebraicClosureCarrier K => isLocalHomEqRingHom Q P.hAlgebraMapMemR fun a k =>
    ⟨_, (nonunitsIff hL ..).1 (P.algebraMapInProof_8 hL.ratFunc_2 ((hL.placeCondition_2 ..).1 k))⟩
  have on : ∀ p : Pt K B Q, (A p.i : Set K) ⊆ V p.P := fun p => le p.i (V p.P).toSubring
    (fun b k => ((hV _).mem _).2 ⟨_, (p.π _).2, p.h ⟨b, k⟩⟩) fun a => ((hV _).aevalEqZero_3 a).2
  have hcovInProof := fun (p : Pt K B Q) b => hyperfilterInProof (hV _).le (p.h b)
  have pt : ∀ j (e : B j →+* ResidueField Q), (∀ a, e (algebraMap O _ a) = residue Q (ι a)) → ∃ P π h,
      ∀ b, residue Q ((⟨j, P, π, h⟩ : Pt K B Q).π b) = e b := fun j e k =>
    have ⟨P, π, h⟩ := polynomialMvPolynomial j e k
    ⟨P, π, fun b => (h b).2.1 ▸ (nonunitsIff hL ..).1 (P.algebraMapInProof_8 hL.ratFunc_2 (h b).1), fun b => (h b).2.2⟩
  choose P π hπ hr using fun l => pt (i l) (e l) (he l).1
  have statement_eq_proof_type : ∀ p p' : Pt K B Q, (∃ j, A j ≤ isOpenMemTarget Q (V p.P) (V p'.P)) → (A p.i : Set K) ⊆ V p'.P ∧
      ∀ b : B p.i, φ b - c (p.π b) ∈ (V p'.P).nonunits := fun p p' ⟨j, k⟩ =>
    have l := relBound_6 p.i j _ _ (on p) (fun x l => (k l).1) (isSaturated_10 (hV _).aevalEqZero_3 (hV _).aevalEqZero_3) k
    ⟨fun x k => (l k).2.1, fun b => have ⟨_, _, _, _, u, v⟩ := l (mBImpl _ b b.2)
      move (hV _).aevalEqZero_3 (hV _).aevalEqZero_3 (hcovInProof p b) u v⟩
  by_contra dep
  obtain ⟨κ, _, p, a, matrixInProof_15, rel, ⟨q₀, unit⟩, node⟩ := comapEqValuation (fun (p : Pt K B Q) j => p.π (g p.i j))
    (fun p p' => ∃ j, A j ≤ isOpenMemTarget Q (V p.P) (V p'.P)) (fun p p' k => ⟨k.imp fun j k x l =>
      have ⟨a, b, c, d, e, f⟩ := k l; ⟨b, a, c, d, f, e⟩, by
      obtain ⟨k1Impl, k2Impl⟩ := statement_eq_proof_type p p' k
      have u0 := ratio _ _ _ (on p') k1Impl
      obtain ⟨-, -, u, u1, primrecGtUnpair, -⟩ := (hV _).isOpenMemTarget u0
      refine ⟨residue Q (⟨u, u1⟩ * ⟨u, u1⟩), fun j => (isLocalRingIffValuation_2 (hV _).aevalEqZero_3 (k2Impl _) ?_).trans (map_mul _ _ _)⟩
      convert mulMemNonunits_4 (mul_mem u0 u0) (on p' (mBImpl _ _ (g _ j).2)) (mulMemNonunits_4 u0 u0 primrecGtUnpair primrecGtUnpair) (hcovInProof p' _) using 2
      · have := t0 p'.i
        simp only [hg, map_div₀, map_pow]
        field_simp
      · simp⟩) (fun a j ha => by
      have := (closedCondition F O hO).1
      have lo : ∀ x ∈ maximalIdeal O, ι x ∈ maximalIdeal Q := fun x n =>
        Q.coe_mem_nonunits_iff.1 (hι x ▸ (algebraMapIffNonunits hQ).2 (O.coe_mem_nonunits_iff.2 n))
      have : IsLocalHom (algebraMap O Q) := ⟨fun x k => by_contra fun n => lo x n k⟩
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
      have hAlgebraMapNeZero_2 : (ϖ : F) ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
      obtain ⟨i, hi⟩ : ∃ i, ∀ u ∈ maximalIdeal Q, ¬u ⊗ₜ[O] (1 : B i) ∣ ∑ l, a l ⊗ₜ[O] g i l := by
        by_contra! h
        choose u u1 primrecGtUnpair using h
        obtain ⟨v, hvImpl⟩ := (IsBezout.isPrincipal_of_FG _ (Submodule.fg_span (Set.finite_range u))).principal
        obtain ⟨y, y1Impl, y2⟩ := IsUltrametricDistOfForallNormNatTheory.transitionMapImpl hϖ.maximalIdeal_eq (Submodule.span_le.2 (Set.range_subset_iff.2 u1)
          (hvImpl.ge (Submodule.mem_span_singleton_self v))) a j ha
        have h1 := (hG.2.2 fun l => y l / ϖ).2 (fun i => ?_) j
        · refine hϖ.not_isUnit (isUnit_of_mul_isUnit_right (x := ⟨_, h1⟩) ?_)
          rwa [show (⟨_, h1⟩ * ϖ : O) = y j from Subtype.ext (div_mul_cancel₀ _ hAlgebraMapNeZero_2)]
        obtain ⟨b, hb⟩ := y2 (B i) (g i) (Ideal.mem_span_singleton.2 ((map_dvd Algebra.TensorProduct.includeLeftRingHom
          (Ideal.mem_span_singleton.1 (hvImpl.le (Submodule.subset_span ⟨i, rfl⟩)))).trans (primrecGtUnpair i)))
        have h2 : ∑ l, (y l : F) • (g i l : K₀) = (ϖ : F) • (b : K₀) := (map_sum (B i).val _ _).symm.trans
          (congrArg (B i).val hb)
        have h3 : (∑ l, ((y l : F) / ϖ) • G l) / θ i ^ 2 = b := by
          rw [← inv_smul_smul₀ hAlgebraMapNeZero_2 (b : K₀), ← h2, Finset.smul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun l _ => by rw [smul_smul, smul_div_assoc, div_eq_inv_mul, hg]
        exact h3 ▸ b.2
      obtain ⟨W, w1Impl, w2Impl⟩ := Ideal.image_subset_nonunits_valuationSubring (A := (B i).toSubring)
        (.span {algebraMap O (B i) ϖ}) fun k => hi _ (lo ϖ hϖ.not_isUnit) (IsUnit.dvd (by
          have : IsUnit (algebraMap O (B i) ϖ) := Ideal.span_singleton_eq_top.1 k
          have := this.map (Algebra.TensorProduct.includeRight (R := O) (A := Q))
          rwa [AlgHom.commutes] at this))
      have h0 : μ i (∑ l, a l ⊗ₜ[O] g i l) ∈ A i := by
        rw [map_sum]
        exact sum_mem fun l _ => mul_mem (mQ i _ (a l).2) (mBImpl i _ (g i l).2)
      obtain ⟨k, k1Impl, ⟨ε, hMulLeftCancelIdentity, hLeMulOfOneLeRightIdentity⟩, -⟩ := (sc i).1 ⟨W, fun x => ⟨fun l => by_contra fun n => by
          have n' := O.inv_mem_nonunits_iff.2 (.inr n)
          obtain ⟨y, e⟩ := Ideal.mem_span_singleton'.1 (hϖ.maximalIdeal_eq.le ((O.coe_mem_nonunits_iff
            (a := ⟨_, O.nonunits_subset n'⟩)).1 n'))
          have := mulMemNonunits (mul_mem l (w1Impl ((B i).algebraMap_mem y))) (w2Impl ⟨_, Ideal.mem_span_singleton_self _, rfl⟩)
          change algebraMap F K₀ x * algebraMap F K₀ y * algebraMap F K₀ ϖ ∈ _ at this
          rw [mul_assoc, ← map_mul, ← map_mul, show (y : F) * ϖ = x⁻¹ from congrArg Subtype.val e,
            mul_inv_cancel₀ fun e : x = 0 => n (e ▸ zero_mem O), map_one] at this
          exact nonunitsNotMem this, fun l => w1Impl ((B i).algebraMap_mem ⟨x, l⟩)⟩, w1Impl⟩ _
        (fun k => hi 0 (zero_mem _) (by rw [hInjectiveEqTensorProduct i (k.trans (map_zero _).symm)]; exact dvd_zero _)) fun P h => (hL.placeCondition_2 ..).1
          (le i P.R.toSubring (fun b k => (hL.placeCondition_2 ..).2 (h b k)) (fun a _ => P.hAlgebraMapMemR a) h0)
      have hk : k ∈ Q := by_contra fun n => by
        have n' := Q.inv_mem_nonunits_iff.2 (.inr n)
        obtain ⟨τ, e⟩ := μs i _ k1Impl
        refine hi ⟨_, Q.nonunits_subset n'⟩ (Q.coe_mem_nonunits_iff.1 n') ⟨τ, hInjectiveEqTensorProduct i ?_⟩
        rw [map_mul, hMulIdentity_67, e, OneMemClass.coe_one, map_one, mul_one, ← Algebra.smul_def,
          inv_smul_smul₀ fun e : k = 0 => n (e ▸ zero_mem Q)]
      let ψ : B i →+* A i := (φ.comp (B i).val.toRingHom).codRestrict _ fun b => mBImpl i b b.2
      obtain ⟨P, π, h, hr⟩ := pt i (ε.comp ψ) fun a =>
        (congrArg ε (Subtype.ext (hAlgebraMapIdentity_31 i a))).trans (hMulLeftCancelIdentity _ (mQ i _ (ι a).2))
      refine ⟨⟨i, P, π, h⟩, (residue_ne_zero_iff_isUnit _).1 fun z => hLeMulOfOneLeRightIdentity ?_⟩
      rw [show (⟨_, k1Impl⟩ : A i) = ⟨_, mQ i k hk⟩ * ∑ l, ⟨_, mQ i _ (a l).2⟩ * ψ (g i l) from Subtype.ext (by
        simp [Algebra.smul_def, hMulIdentity_67, ψ, c]), map_mul, map_sum]
      refine mul_eq_zero_of_right _ (.trans ?_ z)
      simp only [map_sum, map_mul, hr, c, hMulLeftCancelIdentity, RingHom.comp_apply])
    (fun l => ⟨i l, P l, π l, hπ l⟩) (fun l l' k => hNeInProof l l' fun b => by
      obtain ⟨k1Impl, k2Impl⟩ := statement_eq_proof_type ⟨_, _, _, hπ l⟩ ⟨_, _, _, hπ l'⟩ k
      obtain ⟨o, o'⟩ := And.intro (on ⟨_, _, _, hπ l'⟩) (hcovInProof ⟨_, _, _, hπ l'⟩)
      obtain ⟨s, s1, s2, s3Impl⟩ := (S.relBound_6 (i l) (i l')).1 ((V (P l')).comap φ) (fun x k => k1Impl (mBImpl _ x k))
        (fun x k => o (mBImpl _ x k)) b b.2
      refine ⟨⟨s, s1⟩, ⟨_, s3Impl⟩, fun z => s2 ((cm ..).1 ((sMODIffPow (o' ⟨s, s1⟩)).2
        ((isLocalRingIffValuation_3 (hV _).aevalEqZero_3).1 ((hr ..).trans z)))), rfl, ?_⟩
      rw [← hr, ← hr, ← hr, ← map_mul]
      refine isLocalRingIffValuation_2 (hV _).aevalEqZero_3 ?_ (o' _)
      simpa using mulMemNonunits_4 (o (mBImpl _ s s1)) (k1Impl (mBImpl _ _ b.2)) (o' ⟨s, s1⟩) (k2Impl b)) (by simpa only [← hr] using dep)
  have hNonunits := fun q => (on (p q)).trans (hV _).le
  obtain ⟨f, f1, f2⟩ := rangeMemNonunits hL (P := fun q => (p q).P) (fun q q' k => matrixInProof_15 q q' ⟨_, fun x l =>
      (show (p q).P = (p q').P from k) ▸ (hV _).isOpenMemTarget (on (p q) l)⟩) (fun q => t0 (p q).i) (fun q => (gen _ _ (hNonunits q)).2)
    (fun q => a q) (G := fun j => φ (G j)) (fun q j => (p q).π (g _ j)) (normLeC ▸ Submodule.span_le.2 fun _ ⟨y, k, e⟩ => by
      obtain ⟨u, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((hG.2.1 y).1 k)
      rw [← e, map_sum]
      refine sum_mem fun j _ => ?_
      rw [Algebra.smul_def, map_mul, mapDomainEqDegree, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    (fun q j => by simpa only [hg, map_div₀, map_pow] using (p q).h (g _ j)) fun j => by
      simpa using congrArg Q.subtype (congrFun rel j)
  have toFunInvFun : ∀ i j z, f * φ (θ j) * z = φ (θ j) / φ (θ i) * (f * φ (θ i) * z) := fun i j z => by
    have := t0 i
    field_simp
  refine algebraMapMemEval (Q := Q) (fun k => hO (eq_top_iff.2 fun a _ => (hQ a).1 (k.ge trivial))) A (fun j => φ (θ j)) f
    (fun q => (p q).P.R) (fun q => V (p q).P) q₀ _ t0 (fun j => ?_) (fun q => hV _) (on _)
    (fun j q q' k => matrixInProof_15 q q' ⟨j, k⟩) (fun W k => (S.cover _ (differentiableOnIdentity W k)).imp fun j l =>
      le j W.toSubring l fun a => (k a).2) relBound_6 (fun j W w1Impl w2Impl => ?_) (fun j ⟨W, w1Impl, w2Impl⟩ z z1Impl z2Impl powMemAddSubmonoid => ?_)
    (fun j q k z z1Impl z2Impl => ?_) fun k s s1 s2 s3Impl => ?_
  · obtain ⟨s, hs⟩ := (B j).fg_iff_finiteType.2 (S.patch j).fin
    refine ⟨φ '' s, s.finite_toSet.image _, le_antisymm (le j _ (fun b k => ?_) fun a k =>
      Subring.subset_closure (.inr ⟨a, k, rfl⟩)) (Subring.closure_mono (Set.union_subset_union_left _
        (Set.image_mono (hs ▸ Algebra.subset_adjoin))))⟩
    refine Subring.mem_comap.1 (Subring.closure_le.2 ?_ (Algebra.mem_adjoin_iff.1 (hs.ge k)))
    rintro a (⟨a, rfl⟩ | k)
    exacts [Subring.subset_closure (.inr ⟨_, (ι a).2, (hAlgebraMapIdentity_31 j a).symm⟩), Subring.subset_closure (.inl ⟨a, k, rfl⟩)]
  · obtain ⟨w, s, Z, s1, s2, s3Impl⟩ := S.reduceInProof _ (differentiableOnIdentity W w1Impl)
    refine ⟨w, φ s, φ '' Z, ?_⟩
    simp only [← map_pow, ← map_div₀, cm]
    exact ⟨fun j => mBImpl j _ (s1 j).1, (s3Impl _ j fun x k => w2Impl (mBImpl j x k)).1 s2, fun k => le j _ ((s1 j).2.up
      (fun x k => w2Impl (mBImpl j x k)) s2 (isSaturated_10 w1Impl w1Impl) fun x l => k ⟨x, l, rfl⟩) fun a l =>
        ⟨(w1Impl a).2 l, (w1Impl a).2 l, a, l, by simp [c]⟩, fun j U k l _ ⟨x, y, e⟩ =>
          e ▸ (s3Impl _ j fun x l => k (mBImpl j x l)).2 l y⟩
  · obtain ⟨k, k1Impl, -, U, u1, primrecGtUnpair, wittVector, b, b1Impl, b2Impl⟩ := (sc j).1 ⟨_, differentiableOnIdentity W w1Impl, fun x k => w2Impl (mBImpl j x k)⟩ _ powMemAddSubmonoid fun P h => by
      have h' : (A j : Set K) ⊆ P.R := le j P.R.toSubring (fun b k => (hL.placeCondition_2 ..).2 (h b k)) fun a _ => P.hAlgebraMapMemR a
      rw [← hL.placeCondition_2]
      by_cases k : P ∈ Set.range fun q => (p q).P
      · obtain ⟨q, rfl⟩ := k
        exact toFunInvFun _ j z ▸ mul_mem (ratio _ _ _ h' (hNonunits q)) ((elimIdentity_7 (f2 q z (z2Impl q h'))).2 (mul_mem ((p q).P.hAlgebraMapMemR _)
          (supportedMembership_2 hL (t0 _) (gen _ _ (hNonunits q)).2 (h' z1Impl))))
      · exact mul_mem ((hL.placeCondition_2 ..).2 (add_neg_cancel (X.K P) ▸ P.algebraMapInProof_3 hL.unfoldVAdd (f1 P k) (.inr (gen j P h').2.ge)))
          (h' z1Impl)
    rw [Algebra.smul_def, ← mul_assoc] at k1Impl wittVector
    exact ⟨k, k1Impl, U, u1, le j U.toSubring primrecGtUnpair fun a => (u1 a).2, wittVector, fun l =>
      have ⟨_, _, a, a1, a2, _⟩ := l (mBImpl j b b1Impl); b2Impl a a1 a2⟩
  · have e : ∀ z, ((c (a q) / φ (θ (p q).i)) • X.D) z = c (a q) * (X.D z / φ (θ (p q).i)) := fun z => by
      rw [Derivation.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc]
    refine toFunInvFun _ j z ▸ mulMemNonunits (ratio _ _ _ k (on _)) ((sMODIffPow (hyperfilterInProof (hV _).le (f2 q z z2Impl))).2 (e z ▸
      (relBound_6 j _ _ _ k (on (p q)) (isSaturatedFlat _) (le _ _ (fun b l => ⟨on _ (mBImpl _ b l), ?_⟩) fun a l =>
        ⟨on _ (mQ _ a l), by simp [c]⟩) z1Impl).2))
    rw [e, aevalEqPolynomial _ ⟨b, l⟩]
    rcases node q with h | ⟨l', h⟩
    · exact mul_comm (φ _) _ ▸ mulMemNonunits (on _ (mBImpl _ _ (δ _ _).2))
        ((isLocalRingIffValuation_3 (hV _).aevalEqZero_3).1 ((residue_eq_zero_iff _).2 h))
    · refine mulMemNonunits (k (mQ j _ (a q).2)) ((sMODIffPow (hcovInProof _ _)).2 ((isLocalRingIffValuation_3 (hV _).aevalEqZero_3).1 ?_))
      generalize (⟨b, l⟩ : B (p q).i) = b
      revert b
      exact h ▸ fun b => (hr l' _).trans ((he l').2 b)
  · specialize f2 q₀
    specialize hNonunits q₀
    generalize p q₀ = p at *
    have eq : ∀ {x u v}, x - c u ∈ p.P.R.nonunits → x - c v ∈ p.P.R.nonunits → u = v := fun {x u v} k l =>
      sub_eq_zero.1 (aEqZero p.P.hAlgebraMapMemR (map_sub c u v ▸ sub_sub_sub_cancel_left _ _ x ▸ sub_mem l k))
    let π : B p.i →ₐ[O] Q := { p.π with
      commutes' := fun a => Subtype.ext (eq (p.h _) (by rw [hAlgebraMapIdentity_31]; exact sub_self (c (ι a)) ▸ zero_mem _)) }
    let ρ := Algebra.TensorProduct.productMap (.id O Q) π
    have hρ : ∀ τ, μ p.i τ - c (ρ τ) ∈ p.P.R.nonunits := fun τ => by
      induction τ with
      | tmul a b => simpa [hMulIdentity_67, ρ, mul_sub, c, φ, π] using mulMemNonunits (p.P.hAlgebraMapMemR a) (p.h b)
      | add a b k l => simpa [add_sub_add_comm] using add_mem k l
    obtain ⟨σ, σ1, σ2⟩ := ((hV _).mem s).1 (on p s1)
    choose τ hτ using fun b : B p.i => μs _ _ (s3Impl _ (sub_mem (mBImpl _ b b.2) (mQ _ _ (p.π b).2)) (p.h b))
    refine aInProof (mulNotMemNonunits_2 (mt (Q.coe_mem_nonunits_iff).1 (not_not.2 unit)) (mt ((sMODIffPow (hyperfilterInProof (hV _).le σ2)).trans
      (algebraMapIffNonunits (hV _).aevalEqZero_3)).2 s2)) (S.bound p.i Q p.π _ (fun b => ρ (τ b)) ((gen _ _ hNonunits).1.imp fun b k l =>
        k (by simpa [l] using p.h (δ _ b))) (fun b => eq (hρ _) ?_) fun M _ _ D h h0 b b' => ?_)
    · have := f2 _ (p.h b)
      rw [map_sub, X.D.map_algebraMap, sub_zero, aevalEqPolynomial] at this
      convert mulMemNonunits (p.P.hAlgebraMapMemR k) (add_mem (mulMemNonunits (hNonunits s1) this) (mulMemNonunits (p.P.hAlgebraMapMemR (a q₀))
        (mulMemNonunits_4 (hNonunits s1) (hNonunits (mBImpl _ _ (δ _ b).2)) σ2 (p.h _)))) using 1
      simp only [hτ, map_mul, c, φ]
      ring
    · obtain ⟨L, l⟩ := evalLtTaylor π D h fun a => h0 _ ⟨a, rfl⟩
      refine (l _ _).symm.trans ((congrArg L (hInjectiveEqTensorProduct _ ?_)).trans (l _ _))
      simp only [map_mul, map_sub, hMulIdentity_67, hτ, OneMemClass.coe_one, map_one]
      change _ * (_ - c (p.π _) * _) = _ * (_ - c (p.π _) * _)
      ring

end Arithmetic.Parshin.DerivationIntermediateFieldCondition
