module
public import P.NumberFieldHouses.PlaneModels.Approx2

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace AlgebraicFunctionFields.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]
open OfSubmoduleQuotientExpEqOneTheory WithZero

theorem existsSubmonoidEnd_2 : ∃ t : F, submonoidEnd k t := (submoduleInProof_4.ex (k := k) (F := F)).imp fun _ h => ⟨h.1⟩

theorem valuationIdentityIdentity_3 (f : F) (P : valuationSubringInProof k F) : natDegreeBound k f P = P.valuationIdentity f := by
  have : (Function.support fun P : valuationSubringInProof k F => P.valuationIdentity f).Finite := by
    rcases eq_or_ne f 0 with rfl | hf
    · simp [valuationSubringInProof.valuationIdentity]
    obtain ⟨t, h⟩ := existsSubmonoidEnd_2 (k := k) (F := F)
    obtain ⟨D, hD⟩ := h.evalDistinct_3 hf
    exact D.hasFiniteSupport.subset fun P hP e => hP (by simp [valuationSubringInProof.valuationIdentity, hD P, e])
  rw [natDegreeBound, dif_pos this]
  rfl

theorem subtypeIdentity_8 {f : F} (hf : f ≠ 0) : ValuationSubringWithZeroCondition_2 f (natDegreeBound k f) := fun P => by rw [valuationIdentityIdentity_3, P.subtypeIdentity hf]

theorem valueEqZero_795 : natDegreeBound k (0 : F) = 0 := Finsupp.ext fun P => by simp [valuationIdentityIdentity_3, valuationSubringInProof.valuationIdentity]

theorem subtypeIdentity_3 {f : F} (hf : f ≠ 0) : ValuationSubringWithZeroCondition f (natDegreeBound k f)⁻ := expZeroFinsupp (subtypeIdentity_8 hf)

theorem dEqE_4 {X : Type} {D E : X →₀ ℤ} (h : D ≤ E) (hd : E.degree ≤ D.degree) : D = E := by
  obtain ⟨y, e⟩ := OfSubmoduleQuotientExpEqOneTheory.finsuppIdentity_40 (sub_nonneg.2 h) (N := 0) (le_antisymm (by
    rw [map_sub]; simpa using hd) (degreeNonneg (sub_nonneg.2 h)))
  exact (sub_eq_zero.1 (by simpa using e)).symm

theorem mulEqEval {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) : natDegreeBound k (f * g) = natDegreeBound k f + natDegreeBound k g := Finsupp.ext fun P => by
  simp only [Finsupp.add_apply, valuationIdentityIdentity_3, P.orderIdentity_2 hf hg]

theorem powIdentity_28 (f : F) (n : ℤ) : natDegreeBound k (f ^ n) = n • natDegreeBound k f := Finsupp.ext fun P => by
  simp only [Finsupp.smul_apply, valuationIdentityIdentity_3, P.valuationIdentityIdentity, smul_eq_mul]

theorem rangeIff_8 {f : F} : natDegreeBound k f = 0 ↔ f ∈ Set.range (algebraMap k F) := by
  refine ⟨fun h => by_contra fun c => ?_, by
    rintro ⟨a, rfl⟩; exact Finsupp.ext fun P => by simp [valuationIdentityIdentity_3, P.algebraMapEqZero]⟩
  obtain ⟨P, hP⟩ := existsHeightOneSpectrumAsIdeal (transcendentalIffRange.2 c) 0
  rw [map_zero, sub_zero, subtypeIdentity_8 (fun e => c ⟨0, by simp [e]⟩) P, h] at hP
  simp at hP

theorem degreeEqFinrank_2 {t : F} (ht : Transcendental k t) : (natDegreeBound k t)⁺.degree = finrank k⟮t⟯ F := by
  have h := (submonoidEnd.mk ht).fderivIdentity
  rw [countableLeIntermediateField (y := t⁻¹) (by simpa using inv_mem (mem_adjoin_simple_self k t⁻¹))
    (inv_mem (mem_adjoin_simple_self k t)), ← h.degreeEqFinrank (expZeroFinsupp (mapInvInProof
      (subtypeIdentity_8 fun e : t = 0 => ht (e ▸ isAlgebraic_zero)))), neg_neg]
  rfl

theorem degreeEqFinrank {t : F} (ht : Transcendental k t) : (natDegreeBound k t)⁻.degree = finrank k⟮t⟯ F := (submonoidEnd.mk ht).degreeEqFinrank (subtypeIdentity_3 fun e => ht (e ▸ isAlgebraic_zero))

theorem pderivLeTotalDegree (f : F) : (natDegreeBound k f).degree = 0 := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [valueEqZero_795, map_zero]
  · exact existsSubmonoidEnd_2.elim fun _ h => h.degreeEqZero_2 (subtypeIdentity_8 hf)

theorem iffRangeIffMapOne {D : Dv k F} : D ∈ submoduleInProof_244 k F ↔ ∃ f : F, f ≠ 0 ∧ natDegreeBound k f = D := by
  have one : natDegreeBound k (1 : F) = 0 := rangeIff_8.2 ⟨1, map_one _⟩
  refine ⟨fun h => ?_, fun ⟨f, _, h⟩ => Submodule.subset_span ⟨f, h⟩⟩
  induction h using Submodule.span_induction with
  | mem D h =>
    obtain ⟨f, rfl⟩ := h
    rcases eq_or_ne f 0 with rfl | e
    exacts [⟨1, one_ne_zero, one.trans valueEqZero_795.symm⟩, ⟨f, e, rfl⟩]
  | zero => exact ⟨1, one_ne_zero, one⟩
  | add D E _ _ h h' =>
    obtain ⟨f, pairIdentity, rfl⟩ := h
    obtain ⟨g, g0Impl, rfl⟩ := h'
    exact ⟨f * g, mul_ne_zero pairIdentity g0Impl, mulEqEval pairIdentity g0Impl⟩
  | smul n D _ h =>
    obtain ⟨f, pairIdentity, rfl⟩ := h
    exact ⟨f ^ n, zpow_ne_zero _ pairIdentity, powIdentity_28 f n⟩

theorem addIff_4 {D : Dv k F} {f : F} (hf : f ≠ 0) : f ∈ pImpl D ↔ 0 ≤ natDegreeBound k f + D := by
  rw [valuationIdentityIff_3 hf, Finsupp.le_def]
  exact forall_congr' fun P => by
    rw [Finsupp.add_apply, valuationIdentityIdentity_3, Finsupp.zero_apply, neg_le_iff_add_nonneg', add_comm]

instance instFiniteDimensional_2 (D : Dv k F) : FiniteDimensional k (pImpl D) := existsSubmonoidEnd_2.elim fun _ h => h.instFiniteDimensionalFractionRing D

theorem botIdentity_4 {D : Dv k F} (hD : D.degree < 0) : pImpl D = ⊥ := existsSubmonoidEnd_2.elim fun _ h => h.botIdentity_4 hD

theorem canonicalHeightsEqOne_2 : canonicalHeights_2 (0 : Dv k F) = 1 := by
  obtain ⟨t, h⟩ := existsSubmonoidEnd_2 (k := k) (F := F)
  have a := h.canonicalHeightsLeDegree (D := 0) (by simp)
  have b := finrankLeNcard (D := (0 : Dv k F)) (s := fun _ : Unit => (1 : F))
    (linearIndependent_unique_iff.2 one_ne_zero) fun _ => withZeroIff.2 fun P => by simp
  simp only [map_zero, zero_add, Fintype.card_unique] at a b
  omega

theorem canonicalHeightsLeDegree {D : Dv k F} (hD : -1 ≤ D.degree) : (canonicalHeights_2 D : ℤ) ≤ D.degree + 1 := existsSubmonoidEnd_2.elim fun _ h => h.canonicalHeightsLeDegree hD

theorem canonicalHeightsBound (D : Dv k F) (P : valuationSubringInProof k F) :
    canonicalHeights_2 (D - mvPolynomialEqAeval P) ≤ canonicalHeights_2 D ∧ canonicalHeights_2 D ≤ canonicalHeights_2 (D - mvPolynomialEqAeval P) + 1 := existsSubmonoidEnd_2.elim fun _ h => h.canonicalHeightsBound D P

theorem canonicalHeightsBound_2 (D : Dv k F) {E : Dv k F} (hE : 0 ≤ E) :
    (canonicalHeights_2 D : ℤ) ≤ canonicalHeights_2 (D - E) + E.degree := existsSubmonoidEnd_2.elim fun _ h => h.canonicalHeightsBound_2 D hE

theorem canonicalHeightsIdentity_5 {D : Dv k F} (hD : D ∈ submoduleInProof_244 k F) (E : Dv k F) : canonicalHeights_2 (E + D) = canonicalHeights_2 E := by
  obtain ⟨f, pairIdentity, rfl⟩ := iffRangeIffMapOne.1 hD
  rw [← sub_neg_eq_add, canonicalHeights_2, subEqLinearMap (inv_ne_zero pairIdentity) (mapInvInProof (subtypeIdentity_8 pairIdentity))]
  exact (Submodule.equivMapOfInjective _ (mul_right_injective₀ (inv_ne_zero pairIdentity)) _).finrank_eq.symm

theorem dMembership_2 {D : Dv k F} (hD : D.degree = 0) (h : 0 < canonicalHeights_2 D) : D ∈ submoduleInProof_244 k F := by
  obtain ⟨f, hf, pairIdentity⟩ := (Submodule.ne_bot_iff (pImpl D)).1 fun e => by
    rw [canonicalHeights_2, e, finrank_bot] at h; exact h.false
  have := dEqE_4 ((addIff_4 pairIdentity).1 hf) (by rw [map_add, pderivLeTotalDegree, hD, map_zero, add_zero])
  rw [eq_neg_of_add_eq_zero_right this.symm]
  exact neg_mem (Submodule.subset_span ⟨f, rfl⟩)

theorem finsuppIdentity_40 {X : Type} {D : X →₀ ℤ} (hD : 0 ≤ D) {N : ℕ} (hN : D.degree = N) :
    ∃ y : Fin N → X, D = ∑ j, Finsupp.single (y j) 1 := OfSubmoduleQuotientExpEqOneTheory.finsuppIdentity_40 hD hN

theorem dEqE {X : Type} {D E : X →₀ ℤ} (h : D ≤ E) (hd : E.degree ≤ D.degree) :
    D = E := dEqE_4 h hd

theorem heightOneSpectrumEqAsIdeal_2 {t : F} (ht : Transcendental k t) {S : Set k} (hS : S.Finite) :
    {P : valuationSubringInProof k F | P.ev t ∈ S}.Finite := (submonoidEnd.mk ht).heightOneSpectrumEqAsIdeal_2 hS

theorem rangeStep_2 {f : F} (hf : f ≠ 0) : {P : valuationSubringInProof k F | P.1 f ≠ 1}.Finite := (natDegreeBound k f).hasFiniteSupport.subset fun P hP e => hP (by rw [subtypeIdentity_8 hf P, e]; rfl)

theorem valuationIdentityEqAlgebraMap {t : F} (ht : k⟮t⟯ = ⊤) : ∃ e : Option k ≃ valuationSubringInProof k F, (e none).valuationIdentity t = -1 ∧
    ∀ a, natDegreeBound k (t - algebraMap k F a) = mvPolynomialEqAeval (e (some a)) - mvPolynomialEqAeval (e none) := by
  classical
  have tr : Transcendental k t := fun c => by
    obtain ⟨u, h, -⟩ := submoduleInProof_4.ex (k := k) (F := F)
    have : k⟮t⟯ ≤ algebraicClosure k F := adjoin_simple_le_iff.2 (mem_algebraicClosure_iff.2 c)
    exact h (mem_algebraicClosure_iff.1 (this (ht ▸ mem_top)))
  have one : ∀ a : k, finrank k⟮t - algebraMap k F a⟯ F = 1 := fun a => by
    rw [countableLeIntermediateField (y := t) (sub_mem (mem_adjoin_simple_self k t) (IntermediateField.algebraMap_mem _ a)) (by
      simpa using add_mem (mem_adjoin_simple_self k (t - algebraMap k F a)) (IntermediateField.algebraMap_mem _ a)),
      ht, IntermediateField.finrank_top]
  have sg : ∀ D : Dv k F, 0 ≤ D → D.degree = (1 : ℕ) → ∃ P, D = mvPolynomialEqAeval P := fun D h1 h2 =>
    (finsuppIdentity_40 h1 h2).elim fun y e => ⟨y 0, by simpa using e⟩
  have ta := fun a => (lieSub_5 ⟨tr⟩ a).tr
  have n0 : ∀ a, t - algebraMap k F a ≠ 0 := fun a e => ta a (e ▸ isAlgebraic_zero)
  choose z hz using fun a => sg _ (posPart_nonneg _) ((degreeEqFinrank_2 (ta a)).trans (congrArg _ (one a)))
  choose w hw using fun a => sg _ (negPart_nonneg _) ((degreeEqFinrank (ta a)).trans (congrArg _ (one a)))
  have primrecGtEncode : ∀ a P, P = z a ↔ P.1 (t - algebraMap k F a) < 1 := fun a P => by
    have := DFunLike.congr_fun (hz a) P
    rw [← P.valuationIdentityPos (n0 a), ← valuationIdentityIdentity_3]
    change max (natDegreeBound k _ P) 0 = _ at this
    rw [Finsupp.single_apply] at this
    rw [eq_comm]
    split_ifs at this with c <;> simp only [c, true_iff, false_iff] <;> omega
  have finrankEqSubmodule : ∀ a P, P = w a ↔ 1 < P.1 t := fun a P => by
    have := DFunLike.congr_fun (hw a) P
    rw [show 1 < P.1 t ↔ 1 < P.1 (t - algebraMap k F a) from ⟨fun e => by
      rwa [P.1.map_sub_eq_of_lt_left ((algebraMapBound P a).trans_lt e)], fun e => not_le.1 fun c =>
        e.not_ge (P.1.map_sub_le c (algebraMapBound P a))⟩, ← not_le, ← P.vAddIffValuation, ← valuationIdentityIdentity_3, not_le]
    change max (-natDegreeBound k _ P) 0 = _ at this
    rw [Finsupp.single_apply] at this
    rw [eq_comm]
    split_ifs at this with c <;> simp only [c, true_iff, false_iff] <;> omega
  have le : ∀ a, (z a).1 t ≤ 1 := fun a => by
    simpa using (z a).1.map_add_le ((primrecGtEncode a _).1 rfl).le (algebraMapBound _ a)
  have ddImpl : ∀ a, natDegreeBound k (t - algebraMap k F a) = mvPolynomialEqAeval (z a) - mvPolynomialEqAeval (w 0) := fun a => by
    rw [(finrankEqSubmodule a _).2 ((finrankEqSubmodule 0 _).1 rfl), ← hz, ← hw, posPart_sub_negPart]
  refine ⟨Equiv.ofBijective (fun o => o.elim (w 0) z) ⟨?_, fun P => ?_⟩, ?_, ddImpl⟩
  · rintro (_ | a) (_ | b) e
    · rfl
    · exact absurd ((finrankEqSubmodule 0 _).1 e.symm) (le b).not_gt
    · exact absurd ((finrankEqSubmodule 0 _).1 e) (le a).not_gt
    · exact congrArg _ (((z b).optionEquivLeftEqAeval ((primrecGtEncode a _).1 e.symm)).symm.trans ((z b).optionEquivLeftEqAeval ((primrecGtEncode b _).1 rfl)))
  · rcases le_or_gt (P.1 t) 1 with c | c
    exacts [⟨some _, ((primrecGtEncode _ P).2 (P.specMapIdentity c)).symm⟩, ⟨none, ((finrankEqSubmodule 0 P).2 c).symm⟩]
  · have := DFunLike.congr_fun (ddImpl 0) (w 0)
    have ne : z 0 ≠ w 0 := fun e => (le 0).not_gt ((finrankEqSubmodule 0 _).1 e)
    change (w 0).valuationIdentity t = -1
    simpa [valuationIdentityIdentity_3, ne] using this

end AlgebraicFunctionFields.V

end
