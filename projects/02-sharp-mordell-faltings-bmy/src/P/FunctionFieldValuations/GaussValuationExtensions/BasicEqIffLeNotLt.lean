import P.FunctionFieldValuations.GaussValuationExtensions.ContractDataAtlasLocContractData

namespace Arithmetic.FunctionFieldValuations.BasicCastAddOneTheory
open AlgebraicFunctionFields.V IsLocalRing
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

def natDegreeNeEval (x : L) (t e : K) : L := (x - algebraMap K L t) / algebraMap K L e

def Flat (x : L) (T : Finset K) (O : Subring L) : Prop := ∀ t ∈ T, ∃ e, SubringCondition_4 O (natDegreeNeEval x t e)

variable {x f y : L} {T : Finset K} {a t e e' : K}

theorem valuationIffCoeff {U : ValuationSubring L} : SubringCondition_4 U.toSubring y ↔ U.valuation y = 1 := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    have a1 := (U.valuation_le_one_iff y).2 h1
    have a2 := (U.valuation_le_one_iff y⁻¹).2 h2
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h0))] at a2
    exact le_antisymm a1 a2
  · intro h
    exact ⟨fun z => by simp [z] at h, (U.valuation_le_one_iff y).1 h.le,
      (U.valuation_le_one_iff y⁻¹).1 (by simp [h])⟩

theorem divMulDivCancel {O O' : Subring L} (h : O ≤ O') (u : SubringCondition_4 O y) : SubringCondition_4 O' y := ⟨u.1, h u.2.1, h u.2.2⟩

theorem Flat.mono {O O' : Subring L} (h : O ≤ O') (u : Flat x T O) : Flat x T O' :=
  fun t ht => (u t ht).imp fun _ => divMulDivCancel h

theorem algebraMapDistinct_4 (h : natDegreeNeEval x t e ≠ 0) : x - algebraMap K L t ≠ 0 ∧ algebraMap K L e ≠ 0 := by
  simpa only [natDegreeNeEval, div_ne_zero_iff] using h

theorem algebraMapIdentity_21 (x : L) (a t : K) (he : e ≠ 0) (e' : K) :
    natDegreeNeEval x t e' = natDegreeNeEval x a e * algebraMap K L (e / e') + algebraMap K L ((a - t) / e') := by
  have : algebraMap K L e ≠ 0 := (map_ne_zero _).2 he
  simp only [natDegreeNeEval, map_div₀, map_sub]
  rw [div_mul_div_cancel₀ this, ← add_div, sub_add_sub_cancel]

theorem toSubringInProof_11 {U V : ValuationSubring L} (hU : HermiteCondition W U) (hV : HermiteCondition W V) (h : U.toSubring ≤ V.toSubring)
    (h1 : SubringCondition_4 V.toSubring (natDegreeNeEval x t e)) (h2 : SubringCondition_4 U.toSubring (natDegreeNeEval x t e')) :
    SubringCondition_4 U.toSubring (natDegreeNeEval x t e) := by
  obtain ⟨n1, n2Impl⟩ := algebraMapDistinct_4 h1.1
  have toNNRealSubmodule := (algebraMapDistinct_4 h2.1).2
  have c1 : algebraMap K L (e' / e) = natDegreeNeEval x t e * (natDegreeNeEval x t e')⁻¹ := by
    simp only [natDegreeNeEval, map_div₀]; field_simp
  have c2 : algebraMap K L (e / e') = (natDegreeNeEval x t e)⁻¹ * natDegreeNeEval x t e' := by
    simp only [natDegreeNeEval, map_div₀]; field_simp
  have d1 : algebraMap K L (e' / e) ∈ U.toSubring := (hU _).2 ((hV _).1 (c1 ▸ mul_mem h1.2.1 (h h2.2.2)))
  have d2 : algebraMap K L (e / e') ∈ U.toSubring := (hU _).2 ((hV _).1 (c2 ▸ mul_mem h1.2.2 (h h2.2.1)))
  refine ⟨h1.1, ?_, ?_⟩
  · simpa only [c1, inv_mul_cancel_right₀ h2.1] using mul_mem d1 h2.2.1
  · simpa only [c2, mul_inv_cancel_right₀ h2.1] using mul_mem d2 h2.2.2

theorem matrixInProof_225 {V : ValuationSubring L} (h : MatrixAlgCondition K V y) : V.valuation y = 1 :=
  le_antisymm ((V.valuation_le_one_iff y).2 h.1) (by simpa using h.2 0)

theorem eNeZero {V : ValuationSubring L} (h : MatrixAlgCondition K V (natDegreeNeEval x a e)) : e ≠ 0 :=
  (map_ne_zero _).1 (algebraMapDistinct_4 (valuationIffCoeff.2 (matrixInProof_225 h)).1).2

theorem algebraicIndependentIdentity {V : ValuationSubring L} (hV : HermiteCondition W V) (h : MatrixAlgCondition K V (natDegreeNeEval x a e)) (m : natDegreeNeEval x t e' ∈ V) :
    e / e' ∈ W ∧ (a - t) / e' ∈ W := by
  have e0 := eNeZero h
  have n : algebraMap K L e ≠ 0 := (map_ne_zero _).2 e0
  have k : natDegreeNeEval x t e' = (natDegreeNeEval x a e - algebraMap K L ((t - a) / e)) * algebraMap K L (e / e') := by
    simp only [natDegreeNeEval, map_div₀, map_sub]
    rw [← sub_div, div_mul_div_cancel₀ n, sub_sub_sub_cancel_right]
  have m1 : algebraMap K L (e / e') ∈ V := by
    rw [← V.valuation_le_one_iff] at m ⊢
    rw [k, map_mul] at m
    exact (le_mul_of_one_le_left' (h.2 _)).trans m
  refine ⟨(hV _).1 m1, (hV _).1 ?_⟩
  have := sub_mem m (mul_mem h.1 m1)
  rwa [algebraMapIdentity_21 x a t e0 e', add_sub_cancel_left] at this

theorem algebraMapMemLoc (U : ValuationSubring L) (ha : a ∈ W) : algebraMap K L a ∈ detLog W f U := by
  have k : ∀ φ : L, ∀ z ∈ gen W.toSubring {φ}, z ∈ subringInProof_23 W.toSubring φ := fun φ z hz =>
    subringIffIsIntegral.2 (isIntegral_algebraMap (x := (⟨z, hz⟩ : gen W.toSubring {φ})))
  obtain ⟨φ, p1, p2⟩ : ∃ φ ∈ ({f, f⁻¹} : Set L), φ ∈ U :=
    (U.mem_or_inv_mem f).elim (fun h => ⟨_, .inl rfl, h⟩) fun h => ⟨_, .inr rfl, h⟩
  exact Subring.subset_closure ⟨φ, p1, p2, 1, one_mem _, map_one _, by
    rw [one_mul]; exact k _ _ (algebraMapMemGen ha)⟩

variable [IsAlgClosed K] [submoduleInProof_4 K L]

omit [IsAlgClosed K] [submoduleInProof_4 K L] in
theorem oneIdentity_34 (Q : valuationSubringInProof K L) (h : ¬ (1 < Q.1 x ∨ Q.ev x ∈ T)) (ht : t ∈ T) (he : e ≠ 0) : Q.1 (natDegreeNeEval x t e) = 1 := by
  rw [natDegreeNeEval, map_div₀, Q.2.2 e he, div_one]
  rw [not_or, not_lt] at h
  refine le_antisymm ((Q.1.map_sub _ _).trans (max_le h.1 (algebraMapLeOne Q t))) (not_lt.1 fun c => h.2 ?_)
  rwa [Q.optionEquivLeftEqAeval c]

theorem polynomialEqIdeal (hx : Transcendental K x) (T : Finset K) :
    ∃ A : Finset (valuationSubringInProof K L), ∀ P, P ∈ A ↔ 1 < P.1 x ∨ P.ev x ∈ T := by
  have : {P : valuationSubringInProof K L | 1 < P.1 x ∨ P.ev x ∈ T}.Finite :=
    (heightOneSpectrumEqAsIdeal_2 hx (T.finite_toSet.insert 0)).subset fun P hP => hP.imp P.valueEqZero_124 id
  exact ⟨this.toFinset, fun P => this.mem_toFinset⟩

variable [CharZero K] (h : JoinContractData) (hq : ∀ q : ℚ, (q : K) ∈ W)
include h hq

theorem genLeDetLog (b : AnalyticOnNhdSubfieldCondition L W) : b.ring.toSubring ≤ b.1.V.toSubring := fun y hy =>
  ((((h.basic K L W hq).2.2.2.1 b).2 y).2.1.1 hy).1

theorem toSubringIffPolynomialIdentity (b : AnalyticOnNhdSubfieldCondition L W) (hy : b.1.V.valuation y = 1) :
    SubringCondition_4 b.ring.toSubring y ↔ b.2.1 (b.1.polynomialIdentity y) = 1 := by
  obtain ⟨-, k1Impl, k2Impl⟩ := ((h.basic K L W hq).2.2.2.1 b).2 y
  have m := (b.1.V.valuation_le_one_iff y).1 hy.le
  rw [valuationIffCoeff, eq_iff_le_not_lt, eq_iff_le_not_lt, k2Impl, ValuationSubring.valuation_le_one_iff, k1Impl]
  simp only [m, true_and]

theorem genEqAlgebraMap (hx : Transcendental K x) (V : OrderEmbOfFinCondition L W) (t : K) : ∃ e, V.V.valuation (natDegreeNeEval x t e) = 1 := by
  obtain ⟨e, he⟩ := ((h.basic K L W hq).2.2.1 V).2.1 (x - algebraMap K L t)
  refine ⟨e, ?_⟩
  rw [natDegreeNeEval, map_div₀, ← he, div_self ((map_ne_zero _).2 (sub_ne_zero.2 fun c => transcendentalIffRange.1 hx ⟨t, c.symm⟩))]

theorem flatIff_2 (hx : Transcendental K x) (T : Finset K) (V : OrderEmbOfFinCondition L W) :
    ∃ S : Finset (valuationSubringInProof (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier), ∀ P, P ∈ S ↔ ¬ Flat x T (AnalyticOnNhdSubfieldCondition.ring ⟨V, P⟩).toSubring := by
  obtain ⟨i1Impl, -, i2Impl, -⟩ := h.basic K L W hq
  have i3Impl := (i2Impl V).1
  choose e he using genEqAlgebraMap h hq hx V
  have : {P : valuationSubringInProof (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier | ¬ Flat x T (AnalyticOnNhdSubfieldCondition.ring ⟨V, P⟩).toSubring}.Finite := by
    refine (T.finite_toSet.biUnion fun t _ => rangeStep_2 (k := ResidueField W) (V.polynomialIdentityIffValuation_2.2 (he t))).subset
      fun P hP => by_contra fun c => hP fun t ht => ⟨e t, (toSubringIffPolynomialIdentity h hq ⟨V, P⟩ (he t)).2 (by_contra fun n => c ?_)⟩
    exact Set.mem_biUnion ht n
  exact ⟨this.toFinset, fun P => this.mem_toFinset⟩

theorem notFlatToSubring (b : AnalyticOnNhdSubfieldCondition L W) (ht : t ∈ T) (h1 : b.1.V.valuation (natDegreeNeEval x t e) = 1)
    (h2 : b.2.1 (b.1.polynomialIdentity (natDegreeNeEval x t e)) ≠ 1) : ¬ Flat x T b.ring.toSubring := fun c => by
  obtain ⟨e', u⟩ := c t ht
  exact h2 ((toSubringIffPolynomialIdentity h hq b h1).1
    (toSubringInProof_11 ((h.basic K L W hq).2.2.2.1 b).1 b.1.above (genLeDetLog h hq b) (valuationIffCoeff.2 h1) u))

theorem notFlatBijectiveKer (hT : T.Nonempty) (Q : valuationSubringInProof K L) (hQ : 1 < Q.1 x ∨ Q.ev x ∈ T) :
    ¬ Flat x T (bijectiveKer W Q).toSubring := fun c => by
  have k := ((h.basic K L W hq).2.2.2.2 Q).2
  have one : ∀ t ∈ T, Q.1 (x - algebraMap K L t) = 1 := fun t ht => by
    obtain ⟨e, u0, u1, primrecGtUnpair⟩ := c t ht
    have a1 := ((k _).2.1.1 u1).1
    have a2 := ((k _).2.1.1 primrecGtUnpair).1
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 u0))] at a2
    have := le_antisymm a1 a2
    rwa [natDegreeNeEval, map_div₀, Q.2.2 e ((map_ne_zero _).1 (algebraMapDistinct_4 u0).2), div_one] at this
  obtain ⟨t, ht⟩ := hT
  have le : Q.1 x ≤ 1 := by
    simpa using (Q.1.map_add (x - algebraMap K L t) (algebraMap K L t)).trans (max_le (one t ht).le (algebraMapLeOne Q t))
  exact (Q.specMapIdentity le).ne (one _ (hQ.resolve_left le.not_gt))

theorem flatDetLog (hf : Transcendental K f) (b : AnalyticOnNhdSubfieldCondition L W) (ha : a ∈ T) (hm : MatrixAlgCondition K b.1.V (natDegreeNeEval x a e))
    (ho : natDegreeNeEval x a e ∈ b.detLog f ∨ (natDegreeNeEval x a e)⁻¹ ∈ b.detLog f) (c : Flat x T b.ring.toSubring) : Flat x T (b.detLog f) := by
  have hb := ((h.basic K L W hq).2.2.2.1 b).1
  have k := (h.contractInProof K L W hq f hf b.ring hb).2.2.2.1
  obtain ⟨e₀, u₀⟩ := c a ha
  have u := valuationIffCoeff.1 (toSubringInProof_11 hb b.1.above (genLeDetLog h hq b) (valuationIffCoeff.2 (matrixInProof_225 hm)) u₀)
  have z : natDegreeNeEval x a e ∈ b.detLog f := ho.elim id fun i => by
    simpa only [inv_inv, AnalyticOnNhdSubfieldCondition.detLog] using k _ i (by simp [u])
  intro t ht
  obtain ⟨e', u'⟩ := c t ht
  obtain ⟨g1, g2⟩ := algebraicIndependentIdentity b.1.above hm (genLeDetLog h hq b u'.2.1)
  have m : natDegreeNeEval x t e' ∈ b.detLog f := by
    rw [algebraMapIdentity_21 x a t (eNeZero hm) e']
    exact add_mem (mul_mem z (algebraMapMemLoc _ g1)) (algebraMapMemLoc _ g2)
  exact ⟨e', u'.1, m, k _ m (valuationIffCoeff.1 u')⟩

theorem flatToSubring (hx : Transcendental K x) (hf : Transcendental K f) (b : AnalyticOnNhdSubfieldCondition L W)
    (h1 : ∀ b' : AnalyticOnNhdSubfieldCondition L W, b'.1 ∈ isReducedCompleteOrthogonal W f → b'.detLog f = b.detLog f → b' = b)
    (h2 : ∀ Q : valuationSubringInProof K L, detLog W f (bijectiveKer W Q) = b.detLog f → ¬ (1 < Q.1 x ∨ Q.ev x ∈ T)) : Flat x T b.ring.toSubring := by
  obtain ⟨hb, hb'⟩ := (h.basic K L W hq).2.2.2.1 b
  refine Flat.mono (h.contractInProof K L W hq f hf b.ring hb).2.2.1 fun t ht => ?_
  obtain ⟨e, he⟩ := genEqAlgebraMap h hq hx b.1 t
  have u := valuationIffCoeff.2 he
  have e0 : e ≠ 0 := (map_ne_zero _).1 (algebraMapDistinct_4 u.1).2
  have k := h.locality K L W hq f hf b.ring hb (hb' f).1
  refine ⟨e, u.1, k _ (fun b' a1 a2 => ?_) fun Q a => ?_, k _ (fun b' a1 a2 => ?_) fun Q a => ?_⟩
  · rw [h1 b' a1 a2]; exact u.2.1
  · exact (oneIdentity_34 Q (h2 Q a) ht e0).le
  · rw [h1 b' a1 a2]; exact u.2.2
  · rw [map_inv₀, oneIdentity_34 Q (h2 Q a) ht e0, inv_one]

end Arithmetic.FunctionFieldValuations.BasicCastAddOneTheory
