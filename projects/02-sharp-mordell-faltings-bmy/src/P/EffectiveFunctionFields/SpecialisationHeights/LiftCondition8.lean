import P.EffectiveFunctionFields.SpecialisationHeights.ValuationConditionCondition
import P.EffectiveFunctionFields.SpecialisationHeights.Height
import P.EffectiveFunctionFields.SpecialisationHeights.MatrixIdentity
import P.EffectiveFunctionFields.SpecialisationHeights.ValueEqEval
import P.EffectiveFunctionFields.SpecialisationHeights.FiniteDimensionalLeNcard
import P.EffectiveFunctionFields.SpecialisationHeights.AlgOfSizeEqX

noncomputable section

namespace Arithmetic.MilnorWood.Cone
open MvPolynomial Module Arithmetic.V.EffectiveForm TupleHeightInequality
private theorem existsSubringToSubalgebra {K F M : Type} [Field K] [Field F] [Field M] [Algebra F M] (z : FieldPointAbsoluteValueStrictData K M)
    (E : IntermediateField F M) : ∃ z' : FieldPointAbsoluteValueStrictData K E, (∀ y, y ∈ z'.A ↔ y ∈ z.A ∧ z.val y ∈ E) ∧
      ∀ y ∈ z'.A, ((z'.val y : E) : M) = z.val y := by
  classical
  let B : Subring z.A := (E.toSubalgebra.toSubring).comap z.φ
  let e := B.equivMapOfInjective z.A.subtype Subtype.val_injective
  let subtypeCodRestrict_2 : B →+* E := (z.φ.comp B.subtype).codRestrict E (fun b => Subring.mem_comap.mp b.2)
  have hvalImpl : ∀ {y : K} (hy : y ∈ z.A), z.val y = z.φ ⟨y, hy⟩ := fun hy => by simp [FieldPointAbsoluteValueStrictData.val, hy]
  refine ⟨⟨B.map z.A.subtype, subtypeCodRestrict_2.comp e.symm.toRingHom⟩, ?_, ?_⟩
  · intro y
    constructor
    · rintro ⟨b, hb, rfl⟩
      refine ⟨b.2, ?_⟩
      show z.val (b : K) ∈ E
      rw [hvalImpl b.2]
      simpa [B] using hb
    · rintro ⟨hy, isAlgebraicInProof_148⟩
      refine ⟨⟨y, hy⟩, ?_, rfl⟩
      rw [hvalImpl hy] at isAlgebraicInProof_148
      exact isAlgebraicInProof_148
  · intro y hy
    have hyA : y ∈ z.A := by
      obtain ⟨b, -, rfl⟩ := hy
      exact b.2
    have hb : ((e.symm ⟨y, hy⟩ : B) : z.A) = ⟨y, hyA⟩ := by
      apply Subtype.ext
      have := Subring.coe_equivMapOfInjective_apply B z.A.subtype Subtype.val_injective (e.symm ⟨y, hy⟩)
      rw [RingEquiv.apply_symm_apply] at this
      exact this.symm
    have h1 : (⟨B.map z.A.subtype, subtypeCodRestrict_2.comp e.symm.toRingHom⟩ : FieldPointAbsoluteValueStrictData K E).val y = subtypeCodRestrict_2 (e.symm ⟨y, hy⟩) := by
      simp [FieldPointAbsoluteValueStrictData.val, hy]
    rw [h1, hvalImpl hyA]
    show z.φ ((e.symm ⟨y, hy⟩ : B) : z.A) = z.φ ⟨y, hyA⟩
    rw [hb]

private theorem boundedDegree {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded a P) (hab : a ≤ b) :
    Bounded b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem exceptionalInProof {σ R : Type} [CommRing R] {a b : ℕ} {t : σ → R} (h : Exceptional a t)
    (hab : a ≤ b) : Exceptional b t := by
  obtain ⟨H, h0, hb, hz⟩ := h
  exact ⟨H, h0, boundedDegree hb hab, hz⟩

private theorem algOfSize {ι R : Type} [CommRing R] {a b : ℕ} {y : ι → R} {x : R} (h : AlgOfSize a y x)
    (hab : a ≤ b) : AlgOfSize b y x :=
  exceptionalInProof h hab

private theorem aevalIdentity_43 {σ R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : σ → R)
    (P : MvPolynomial σ ℤ) : aeval (f ∘ x) P = f (aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem aevalMemS_2 {σ R : Type} [CommRing R] (A : Subring R) (x : σ → R) (hx : ∀ i, x i ∈ A)
    (P : MvPolynomial σ ℤ) : aeval x P ∈ A := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [intCast_mem A a]
  | add p q hp hq => rw [map_add]; exact A.add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact A.mul_mem hp (hx i)

private theorem exceptionalInProof_4 {σ F M : Type} [Field F] [Field M] {a : ℕ} {t : σ → F}
    (f : F →+* M) (h : Exceptional a (f ∘ t)) : Exceptional a t := by
  obtain ⟨H, h0, hb, hz⟩ := h
  refine ⟨H, h0, hb, f.injective ?_⟩
  rw [← aevalIdentity_43, hz, map_zero]

private theorem mulLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem powBoundInProof_6 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (Function.id_le_iterate_of_id_le (fun x => mulLePow_3 hG x) k b : b ≤ G^[k] b)

private theorem valueEqZero_200 {K M : Type} [Field K] [Field M] (z : FieldPointAbsoluteValueStrictData K M) : z.val 0 = 0 := by
  simp only [FieldPointAbsoluteValueStrictData.val, z.A.zero_mem, dite_true]
  exact map_zero z.φ


theorem liftCondition_126 : LiftCondition_192 := by
  intro hD hE hMulIdentity_11 G G' hL hS hC hV s e n F _ _ t hns constantZeroNumberField hex
  have hG := hL.1
  have hidImpl : ∀ b, b ≤ G b := mulLePow_3 hG
  have hiterImpl : ∀ b, b ≤ G' b := fun b =>
    (powBoundInProof_6 hG (Nat.zero_le 99) b).trans (hL.2 b)
  have h2InProof_5 : G (G e) ≤ G' e := (powBoundInProof_6 hG (by norm_num : 2 ≤ 99) e).trans (hL.2 e)
  have h2s : G (G s) ≤ G' s := (powBoundInProof_6 hG (by norm_num : 2 ≤ 99) s).trans (hL.2 s)
  have hHee_2 : G s ≤ G e := hG.1 constantZeroNumberField
  set e' := max e (G s) with heImpl
  have hMaxLeIdentity_6 : e' ≤ G e := max_le (hidImpl e) hHee_2
  have hMulLeOfLeOneLeftIdentity_3 : G e' ≤ G' e := (hG.1 hMaxLeIdentity_6).trans h2InProof_5
  have hee' : e ≤ e' := le_max_left _ _
  have hLeMaxRightIdentity_42 : G s ≤ e' := le_max_right _ _
  have hs1 : 1 ≤ s := by omega
  have hG1Impl : G 1 ≤ e' := (hG.1 hs1).trans hLeMaxRightIdentity_42
  have hHeeIdentity : s ≤ e' := constantZeroNumberField.trans hee'
  obtain ⟨K, _, _, τ, hτ, hfg, r, w, hr, hw, hProdFilterIdentity, hgen, hlift⟩ := MapRootsLeCardRootsMapEqNatDegreeTheory.algOfSizeEqX G hC s n hns.le
  obtain ⟨Dv, finrankInProof_22⟩ := CharZeroIntermediateFieldCondition_26.matrixIdentity_42 hD hE τ hτ
  let X : submoduleInProof_4 n := ⟨K, τ, Dv, hτ, finrankInProof_22, hfg⟩
  let Ω := AlgebraicClosure F
  let t' : Fin n → Ω := algebraMap F Ω ∘ t
  have hAevalDistinct_7 : ∀ a ≤ G' e, ¬ Exceptional a t' := fun a ha h =>
    hex (exceptionalInProof (exceptionalInProof_4 (algebraMap F Ω) h) ha)
  obtain ⟨z', hSubgroupIdentity, hgzImpl⟩ := hMulIdentity_11 n K Ω τ t' hτ.1
  have leMaxRight : ∀ a ≤ G' e, ∀ f, AlgOfSize a τ f → f ∈ z'.A := fun a ha f hf => hgzImpl a (hAevalDistinct_7 a ha) f hf
  have h0 : AlgOfSize 1 τ (0 : K) := by
    refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨by simp, ?_⟩, by simp⟩
    simp [MvPolynomial.support_X, MvPolynomial.coeff_X]
  have tendstoAtTop_25 : ∀ l, AlgOfSize (G 1) τ (τ l) :=
    (hS.1 { K := K, τ := Fin n, y := τ, indep := hτ.1 } 1 0 0 h0 h0).2.2.2.2.1
  obtain ⟨-, -, hMonotoneEqMono⟩ := hV e' n X Ω z' (hns.le.trans hHeeIdentity) (fun f hf => leMaxRight _ hMulLeOfLeOneLeftIdentity_3 f hf)
  have hHee_3 : z'.val ∘ τ = t' := funext fun l => (hSubgroupIdentity l).2
  have hvalImpl : ∀ P : MvPolynomial (Fin n) ℤ, z'.val (aeval τ P) = aeval t' P := fun P => by
    rw [((hMonotoneEqMono (Fin n) τ fun l => algOfSize (tendstoAtTop_25 l) hG1Impl).1 P).1]
    exact congrArg (fun u => aeval u P) hHee_3
  have hle : s ≤ G' e := constantZeroNumberField.trans (hiterImpl e)
  have hstar : ∀ x : Ω, AlgOfSize s t' x → ∃ a, AlgOfSize s τ a ∧ z'.val a = x :=
    CardRootsMapEqNatDegreeOfInjectiveTheory.valueEqEval_4 τ z' s t' hlift (fun f hf => leMaxRight s hle f hf) hvalImpl (hAevalDistinct_7 s hle)
  let rangeInProof_118 : Set Ω := Set.range (fun i => z'.val (w i))
  have hValuationIdentity_26 : ∀ i, AlgOfSize s t' (z'.val (w i)) := by
    intro i
    obtain ⟨H, hH0, hb, hz⟩ := hw i
    refine ⟨H, hH0, hb, ?_⟩
    have hfam : ∀ o : Option (Fin n), AlgOfSize e' X.τ (o.elim (w i) τ) := by
      intro o
      cases o with
      | none => exact algOfSize (hw i) hHeeIdentity
      | some l => exact algOfSize (tendstoAtTop_25 l) hG1Impl
    have key := ((hMonotoneEqMono (Option (Fin n)) (fun o => o.elim (w i) τ) hfam).1 H).1
    have hfunImpl : (fun o : Option (Fin n) => o.elim (z'.val (w i)) t') = z'.val ∘ fun o => o.elim (w i) τ := by
      funext o
      cases o with
      | none => rfl
      | some l => exact (hSubgroupIdentity l).2.symm
    rw [hfunImpl, ← key]
    change z'.val (aeval (fun o : Option (Fin n) => o.elim (w i) τ) H) = 0
    rw [hz, valueEqZero_200]
  have oneLeExpExp : ∀ v ∈ rangeInProof_118, ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ s ∧ Polynomial.aeval v q = 0 ∧
      ∀ y : Ω, Polynomial.aeval y q = 0 → y ∈ rangeInProof_118 := by
    rintro v ⟨i, rfl⟩
    obtain ⟨q, hq0Impl, hNatDegreeStrictBound, hqv, hqyImpl⟩ :=
      CardRootsMapEqNatDegreeOfInjectiveTheory.existsPolynomialNatDegree_2 t (fun h => hex (exceptionalInProof h hle)) _ (hValuationIdentity_26 i)
    refine ⟨q, hq0Impl, hNatDegreeStrictBound, hqv, fun y hy => ?_⟩
    obtain ⟨a, ha, rfl⟩ := hstar y (hqyImpl y hy)
    obtain ⟨j, rfl⟩ := hProdFilterIdentity a ha
    exact ⟨j, rfl⟩
  obtain ⟨hcomapEq, schemeInProof_20, hdegImpl⟩ := NcardInsertOfNotMemDvdMapOfIsTheory.finiteDimensionalLeNcard rangeInProof_118 (Set.finite_range _) s oneLeExpExp
  set E := IntermediateField.adjoin F rangeInProof_118 with hBallIdentity_2
  have := hcomapEq
  have hNF : NumberField E :=
    { to_charZero := inferInstance, to_finiteDimensional := Module.Finite.trans F E }
  obtain ⟨z, hmem, hzval⟩ := existsSubringToSubalgebra z' E
  have hclos : ∀ f, AlgOfSize e' τ f → z'.val f ∈ E := by
    intro f hf
    have hc := (hMonotoneEqMono (Fin r) w (fun i => algOfSize (hw i) hHeeIdentity)).2 (by simpa using hr.trans hLeMaxRightIdentity_42) f
      (by rw [hgen]; trivial) hf
    have hsub : Subfield.closure (Set.range (z'.val ∘ w)) ≤ E.toSubfield :=
      Subfield.closure_le.mpr (by rintro _ ⟨i, rfl⟩; exact IntermediateField.subset_adjoin F rangeInProof_118 ⟨i, rfl⟩)
    exact hsub hc
  have hAlgOfSize_11 : ∀ f, AlgOfSize e τ f → f ∈ z.A := fun f hf =>
    (hmem f).2 ⟨leMaxRight e (hiterImpl e) f hf, hclos f (algOfSize hf hee')⟩
  have hMulEqMapMul : ∀ l, τ l ∈ z.A := fun l =>
    (hmem _).2 ⟨(hSubgroupIdentity l).1, by rw [(hSubgroupIdentity l).2]; exact E.algebraMap_mem (t l)⟩
  have hCardLeG_2 : z.val ∘ τ = algebraMap F E ∘ t :=
    funext fun l => Subtype.ext (by rw [Function.comp_apply, hzval _ (hMulEqMapMul l), (hSubgroupIdentity l).2]; rfl)
  have hAevalEqAlgebraMap_16 : ∀ P : MvPolynomial (Fin n) ℤ, aeval t' P = algebraMap F Ω (aeval t P) := fun P =>
    aevalIdentity_43 (algebraMap F Ω) t P
  have hAevalIdentity_150 : ∀ P : MvPolynomial (Fin n) ℤ, aeval τ P ∈ z.A := fun P =>
    (hmem _).2 ⟨aevalMemS_2 z'.A τ (fun l => (hSubgroupIdentity l).1) P,
      by rw [hvalImpl, hAevalEqAlgebraMap_16]; exact E.algebraMap_mem _⟩
  have hAevalEqAlgebraMap_9 : ∀ P : MvPolynomial (Fin n) ℤ, z.val (aeval τ P) = algebraMap F E (aeval t P) := fun P =>
    Subtype.ext (by rw [hzval _ (hAevalIdentity_150 P), hvalImpl, hAevalEqAlgebraMap_16]; rfl)
  have hNcardEqBy : rangeInProof_118.ncard ≤ r := by
    have := Set.ncard_image_le (s := (Set.univ : Set (Fin r))) (f := fun i => z'.val (w i)) (Set.toFinite _)
    rwa [Set.image_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  have hSupportIdentity_2 : finrank F E ≤ G' s := by
    calc finrank F E ≤ s ^ rangeInProof_118.ncard := hdegImpl
      _ ≤ s ^ r := Nat.pow_le_pow_right hs1 hNcardEqBy
      _ ≤ s ^ G s := Nat.pow_le_pow_right hs1 hr
      _ ≤ (G s + 2) ^ (G s + 2) :=
        (Nat.pow_le_pow_left (by linarith [hidImpl s]) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (G s) := hG.2 (G s)
      _ ≤ G' s := h2s
  have hwA : ∀ i, w i ∈ z.A := fun i => hAlgOfSize_11 _ (algOfSize (hw i) constantZeroNumberField)
  have himage : E.val '' Set.range (z.val ∘ w) = rangeInProof_118 := by
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (hzval _ (hwA i)).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, hzval _ (hwA i)⟩
  have hoverImpl : X.Over z F (G' s) := by
    refine ⟨hns.le.trans (hiterImpl s), fun l => ⟨t l, ?_⟩, r, w,
      ⟨hr.trans ((hidImpl (G s)).trans h2s), fun i => algOfSize (hw i) (hiterImpl s)⟩, hgen, ?_⟩
    · exact (congrFun hCardLeG_2 l).symm
    · apply IntermediateField.map_injective E.val
      rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val, himage]
  have hByIdentity_509 : X.AbsoluteValueCastCondition z.val s := by
    intro L _ ρ x hx
    let hEqInProof_81 : FieldPointAbsoluteValueStrictData K L := ⟨z.A, ρ.comp z.φ⟩
    have hzρ : ∀ y, hEqInProof_81.val y = ρ (z.val y) := by
      intro y
      by_cases hy : y ∈ z.A
      · simp [FieldPointAbsoluteValueStrictData.val, hy, hEqInProof_81]
      · simp [FieldPointAbsoluteValueStrictData.val, hy, hEqInProof_81]
    have hLe_113 : ρ ∘ z.val ∘ τ = (ρ.comp (algebraMap F E)) ∘ t := by
      rw [hCardLeG_2]
      rfl
    obtain ⟨a, ha, hax⟩ := CardRootsMapEqNatDegreeOfInjectiveTheory.valueEqEval_4 τ hEqInProof_81 s (ρ ∘ z.val ∘ τ) hlift
      (fun f hf => hAlgOfSize_11 f (algOfSize hf constantZeroNumberField))
      (fun P => by rw [hzρ, hAevalEqAlgebraMap_9, hLe_113, aevalIdentity_43]; rfl)
      (by rw [hLe_113]; exact fun h => hex (exceptionalInProof (exceptionalInProof_4 _ h) hle)) x hx
    exact ⟨a, ha, by rw [← hzρ]; exact hax⟩
  exact ⟨X, E, inferInstance, hNF, inferInstance, z, schemeInProof_20, hSupportIdentity_2, hoverImpl, hAlgOfSize_11, hCardLeG_2,
    fun L _ ρ x hx => hlift L ρ x hx, hByIdentity_509⟩

end Arithmetic.MilnorWood.Cone
